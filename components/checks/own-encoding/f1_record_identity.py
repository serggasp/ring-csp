#!/usr/bin/env python3
"""Check F1c of sec:own-encoding (main.tex): lemma enc:record-fixed end to end.

Random instances I_0 as in f1_keys.py (n0 <= 4, weak and strict
comparisons, order-invariant 0/1 constraints, equalities, U, random A with
values below 2^3).  For each, the normal form I_1 (enc:def-normal), the
copy graph (enc:def-copy-fixed) and the Kruskal tree (enc:def-kruskal) are
built, and the right-hand side of enc:record-fixed,
    sum_f [ (f,T*) pin-consistent ] 2^F(f,T*) varpi(f) A(a_U(f)),
is compared with Z_A(I_0) by brute force.

The sum over fields is restricted to the fields whose pins at an anchor
agree among themselves and with the pins at the ports of the same task at
equal digits.  This is sound: the anchor and the ports of a task are joined
by copy edges, which lie in every T_{>j}, so every other field is
pin-inconsistent with every T and has the term 0.  R0 tests the restriction:
on the instances with at most 2*10^5 fields passing the direction checks,
the restricted and the full sums agree.
Mutation (must be detected): the pins at the tie digits omitted; the sum
then differs from Z_A(I_0).
Run: python3 -I checks/f1_record_identity.py   Prints "[result] PASS"/"FAIL".
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f1_common import random_instance, random_A, NormalForm, Structure  # noqa: E402

SEED = 20261230


def anchor_pins(S, v, bd, omit_tie=False):
    f = (tuple((1, 0) for _ in S.items), tuple(bd if u == v else ('eq', 'eq')
                                                for u in range(S.n)))
    return S.pins(f, omit_tie)[v]


def consistent(pins):
    d = {}
    for j, b in pins:
        if d.setdefault(j, b) != b:
            return None
    return d


def local_fields(S, omit_tie=False):
    bd_c = []
    amap = []
    for v in range(S.n):
        lst = []
        for bd in S.allowed_bounds(v):
            d = consistent(anchor_pins(S, v, bd, omit_tie))
            if d is not None:
                lst.append((bd, d))
        bd_c.append(lst)
    for combo in itertools.product(*bd_c):
        dmap = [d for _, d in combo]
        it_c = []
        for i, (x, y, kind, _) in enumerate(S.items):
            ch = [(j, b) for (j, b) in S.item_choices(i)
                  if dmap[x].get(j, b) == b and dmap[y].get(j, 1 - b) == 1 - b]
            it_c.append(ch)
        for it in itertools.product(*it_c):
            yield (tuple(it), tuple(bd for bd, _ in combo))


def rhs(S, A, fields, omit_tie=False):
    I1 = Instance_value
    tot = 0
    n = 0
    for f in fields:
        n += 1
        T = S.kruskal(f)
        pc, F = S.pin_consistent_and_F(f, T, omit_tie)
        if not pc:
            continue
        vp = S.varpi(f, I1)
        if vp:
            tot += (1 << F) * A[S.aU(f)]
    return tot, n


def Instance_value(c, a):
    kind, sc, data = c
    if kind == 'eq':
        return int(a[sc[0]] == a[sc[1]])
    from f1_common import order_type
    return data.get(order_type([a[x] for x in sc]), 0)


def count_local(S):
    return sum(1 for _ in local_fields(S))


def main():
    rnd = random.Random(SEED)
    done = nonzero = fails = full_checked = 0
    tried = 0
    while done < 120 and tried < 5000:
        tried += 1
        I0 = random_instance(rnd, n0max=4, dommax=3, maxval=3, B=3)
        nf = NormalForm(I0)
        if nf.zero:
            continue
        S = Structure.from_normal_form(nf)
        if len(S.items) > 9:
            continue
        nloc = 0
        for _ in itertools.islice(local_fields(S), 40001):
            nloc += 1
        if nloc > 40000:
            continue
        A = random_A(rnd, I0.U)
        z0 = I0.ZA(A)
        z1, _ = rhs(S, A, local_fields(S))
        done += 1
        nonzero += z0 != 0
        if z0 != z1:
            fails += 1
            print("  FAIL Z0=%d rhs=%d" % (z0, z1))
        nfull = 1
        for i in range(len(S.items)):
            nfull *= len(S.item_choices(i))
        for v in range(S.n):
            nfull *= len(S.allowed_bounds(v))
        if nfull <= 200000 and full_checked < 6:
            zf, _ = rhs(S, A, S.all_fields())
            full_checked += 1
            if zf != z1:
                fails += 1
                print("  FAIL R0 full sum %d, restricted %d" % (zf, z1))
    print("instances %d (Z_A != 0 in %d), restriction compared with the full sum on %d, failures %d"
          % (done, nonzero, full_checked, fails))
    # mutation
    rnd = random.Random(SEED + 3)
    det = False
    for _ in range(400):
        I0 = random_instance(rnd, n0max=3, dommax=3, maxval=3, B=3)
        nf = NormalForm(I0)
        if nf.zero:
            continue
        S = Structure.from_normal_form(nf)
        if len(S.items) > 7:
            continue
        A = random_A(rnd, I0.U)
        z0 = I0.ZA(A)
        nloc = sum(1 for _ in itertools.islice(local_fields(S, True), 20001))
        if nloc > 20000:
            continue
        zm, _ = rhs(S, A, local_fields(S, True), omit_tie=True)
        if zm != z0:
            det = True
            break
    print("mutation 'tie pins omitted' detected:", det)
    ok = fails == 0 and det and nonzero > done // 4 and full_checked > 0
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
