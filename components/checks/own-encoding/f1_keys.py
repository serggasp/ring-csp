#!/usr/bin/env python3
"""Check F1a of sec:own-encoding (main.tex): lem enc:keys.

Random instances I_0 (n0 <= 5 variables, interval domains of size <= 4 in
[0,5], weak and strict comparisons with cycles, so nontrivial strongly
connected components and the zero case, order-invariant 0/1 constraints,
equalities, Boolean variables in U, random A).  For each, the normal form
I_1 of enc:def-normal is built and we test:
  K1  if a strongly connected component holds a strict comparison, Z_A(I_0) = 0;
  K2  otherwise Z_A(I_1) = Z_A(I_0) (brute force over all assignments of both);
  K3  every comparison of I_1 holds at a pair of values exactly if its arc
      holds on keys (all values in the domains);
  K4  tie ranks are injective and below 2^D_iota; keys are distinct;
  K5  sizes: n = 2 n0 + 1, comparisons <= m0, further constraints <= r + 2 n0,
      test pairs <= binom(max(B,2),2) (r + 2 n0) + |U|;
  K6  the first difference (j, b) of two keys gives <, =, > of the values
      as after enc:def-normal (all pairs of tasks and values).
Mutation (must be detected): copies ranked along a topological order of the
strict arcs instead of its reverse; K3 fails.
Run: python3 -I checks/f1_keys.py   Prints "[result] PASS" or "[result] FAIL".
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f1_common import random_instance, random_A, NormalForm  # noqa: E402

SEED = 20261228
B = 3


def first_diff(nf, k1, k2):
    b1, b2 = nf.bits(k1), nf.bits(k2)
    for j in range(nf.D):
        if b1[j] != b2[j]:
            return j + 1, b1[j]
    return None


def check(I0, A, mutate=None):
    """Return list of failure strings."""
    fails = []
    nf = NormalForm(I0, mutate=mutate)
    z0 = I0.ZA(A)
    if nf.zero:
        if z0 != 0:
            fails.append("K1 zero case with Z=%d" % z0)
        return fails, True
    z1 = nf.I1.ZA(A)
    if z1 != z0:
        fails.append("K2 Z1=%d Z0=%d" % (z1, z0))
    for kind, (x, y), _ in nf.cmps:
        for vx in range(nf.doms[x][0], nf.doms[x][1] + 1):
            for vy in range(nf.doms[y][0], nf.doms[y][1] + 1):
                holds = vx <= vy if kind == 'le' else vx < vy
                arc = nf.key(x, vx) < nf.key(y, vy)
                if holds != arc:
                    fails.append("K3 %s %d %d" % (kind, x, y))
    io = nf.iota
    if len(set(io)) != len(io) or max(io) >= 1 << nf.Dio:
        fails.append("K4 tie ranks")
    m0 = sum(1 for c in I0.cons if c[0] in ('le', 'lt'))
    r = len(I0.cons) - m0
    n0 = nf.n0
    if nf.n != 2 * n0 + 1 or len(nf.cmps) > m0 or len(nf.further) > r + 2 * n0:
        fails.append("K5 sizes")
    if len(nf.tests) > (max(B, 2) * (max(B, 2) - 1) // 2) * (r + 2 * n0) + len(I0.U):
        fails.append("K5 tests")
    for x, y in itertools.combinations(range(nf.n), 2):
        for vx in range(nf.doms[x][0], nf.doms[x][1] + 1):
            for vy in range(nf.doms[y][0], nf.doms[y][1] + 1):
                fd = first_diff(nf, nf.key(x, vx), nf.key(y, vy))
                if fd is None:
                    fails.append("K4 equal keys")
                    continue
                j, b = fd
                if j > nf.Dval:
                    pred = '='
                else:
                    pred = '<' if b == 0 else '>'
                true = '<' if vx < vy else ('=' if vx == vy else '>')
                if pred != true:
                    fails.append("K6")
    return fails, False


def main():
    rnd = random.Random(SEED)
    nfail = ntot = nzero = nnz = 0
    allf = []
    trials = 0
    while ntot < 2000:
        trials += 1
        I0 = random_instance(rnd, n0max=5, dommax=4, maxval=5, B=B)
        size = 1
        for lo, hi in I0.doms:
            size *= (hi - lo + 1) ** 2
        if size > 60000:
            continue
        A = random_A(rnd, I0.U)
        f, z = check(I0, A)
        nnz += I0.ZA(A) != 0
        ntot += 1
        nzero += z
        if f:
            nfail += 1
            allf += f
    print("instances %d (zero case %d, Z_A != 0 in %d), failing %d"
          % (ntot, nzero, nnz, nfail))
    for s in allf[:10]:
        print("  FAIL", s)
    # mutation
    rnd = random.Random(SEED + 1)
    detected = False
    for _ in range(300):
        I0 = random_instance(rnd, n0max=4, dommax=3, maxval=4, B=B)
        if not any(c[0] == 'lt' for c in I0.cons):
            continue
        A = random_A(rnd, I0.U)
        try:
            f, z = check(I0, A, mutate='no-reverse')
        except AssertionError:
            continue
        if f:
            detected = True
            break
    print("mutation 'copies ranked without reversal' detected:", detected)
    ok = nfail == 0 and detected and nzero > 0 and nnz > ntot // 4
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
