#!/usr/bin/env python3
"""Check of rem:max-items in main.tex (comparison sets compressed by max items).

Written for the paper.  A max item w = max T for a nonempty set T of variables is a new variable
whose domain is the least interval containing the domains of T, with the comparisons
a(x) <= a(w) for x in T and one circuit constraint with value 0 if a(x) < a(w) for all x in T and
value 1 otherwise.  A comparison set H is replaced by max items and a set H' of comparisons
(here: every block of comparisons from T to U, all strict or all non-strict, becomes
w <= u, respectively w < u, for u in U).

What is tested (a pass is evidence at these sizes, not a proof):
  X1  random instances: integer variables with random interval domains, a random set H of
      comparisons containing one or two complete blocks T -> U (second max item may contain the
      first), and two further order-invariant constraints with random rational values on random
      order types; the partition function Z is the same before and after the replacement;
  X2  interval orders (random intervals, H = all strict pairs u < v with u's interval left of
      v's), represented by the chain w_i = max({w_{i-1}} | P_i \\ P_{i-1}) with comparisons
      w_i < v_i; Z on domains {0,...,n-1} with two further constraints is the same, the
      weighted sums over surjections onto {0,...,n-1} (linear extensions, thm:order-csp with
      j = n) agree, and the size k + sum |T_j| + |H'| is at most 4n.
Mutation, which must be detected by X1 or X2 on some instance:
  M1  the circuit constraint is dropped (only x <= w for x in T is kept).
"""
import itertools
import random
import sys
import time
from fractions import Fraction


def order_type(vals):
    s = sorted(set(vals))
    return tuple(s.index(v) for v in vals)


def random_oi(rng, nvars, arity):
    scope = rng.sample(range(nvars), arity)
    table = {}

    def f(a):
        t = order_type([a[x] for x in scope])
        if t not in table:
            table[t] = Fraction(rng.randint(-3, 5), rng.randint(1, 4))
        return table[t]
    return f


def Z(domains, comparisons, others):
    """domains: list of ranges; comparisons: (x, y, strict); others: functions of a."""
    total = Fraction(0)
    for a in itertools.product(*domains):
        ok = all((a[x] < a[y]) if s else (a[x] <= a[y]) for x, y, s in comparisons)
        if not ok:
            continue
        w = Fraction(1)
        for f in others:
            w *= f(a)
            if w == 0:
                break
        total += w
    return total


def add_max_item(domains, comparisons, others, T, mutate):
    """Append w = max T; return its index."""
    w = len(domains)
    lo = min(domains[x].start for x in T)
    hi = max(domains[x].stop for x in T)
    domains.append(range(lo, hi))
    for x in T:
        comparisons.append((x, w, False))
    if not mutate:
        TT = tuple(T)
        others.append(lambda a, TT=TT, w=w: Fraction(0) if all(a[x] < a[w] for x in TT) else Fraction(1))
    return w


def x1(rng, mutate):
    n = rng.randint(3, 5)
    domains = []
    for _ in range(n):
        lo = rng.randint(0, 2)
        domains.append(range(lo, lo + rng.randint(1, 3)))
    nblocks = rng.randint(1, 2)
    blocks = []
    for _ in range(nblocks):
        T = rng.sample(range(n), rng.randint(1, min(3, n - 1)))
        rest = [v for v in range(n) if v not in T]
        U = rng.sample(rest, rng.randint(1, min(2, len(rest))))
        blocks.append((T, U, rng.random() < 0.5))
    extra = []
    for _ in range(rng.randint(0, 2)):
        x, y = rng.sample(range(n), 2)
        extra.append((x, y, rng.random() < 0.3))
    others = [random_oi(rng, n, rng.randint(2, 3)) for _ in range(2)]
    H = list(extra) + [(x, u, s) for T, U, s in blocks for x in T for u in U]
    z0 = Z(domains, H, others)
    d2, c2, o2 = list(domains), list(extra), list(others)
    prev = None
    for T, U, s in blocks:
        TT = list(T)
        if prev is not None and rng.random() < 0.5:
            # second item contains the first: w2 = max(T2 + {w1}); then w2 dominates T1 too
            TT = TT + [prev[0]]
            for x in prev[1]:
                for u in U:
                    if (x, u, s) not in H:
                        c2.append((x, u, s))  # keep H' equivalent: also compare T1 with U
                        H.append((x, u, s))
            z0 = Z(domains, H, others)
        w = add_max_item(d2, c2, o2, TT, mutate)
        for u in U:
            c2.append((w, u, s))
        prev = (w, T)
    return z0, Z(d2, c2, o2)


def x2(rng, mutate):
    n = rng.randint(2, 5)
    iv = []
    for _ in range(n):
        l = rng.randint(0, 6)
        iv.append((l, l + rng.randint(0, 3)))
    H = [(u, v, True) for u in range(n) for v in range(n) if iv[u][1] < iv[v][0]]
    others = [random_oi(rng, n, 2) for _ in range(2)]
    domains = [range(0, n)] * n
    z0 = Z(domains, H, others)
    order = sorted(range(n), key=lambda v: iv[v][0])
    d2, c2, o2 = list(domains), [], list(others)
    prevP, w = set(), None
    size = 0
    for v in order:
        P = {u for u in range(n) if iv[u][1] < iv[v][0]}
        assert prevP <= P
        if P:
            T = sorted(P - prevP) + ([w] if w is not None else [])
            w = add_max_item(d2, c2, o2, T, mutate)
            size += 1 + len(T)
            c2.append((w, v, True))
            size += 1
        prevP = P
    assert size <= 4 * n, (size, n)
    z1 = Z(d2, c2, o2)
    # weighted sums over surjections onto {0..n-1}
    s0 = sum((Fraction(1) if all(a[x] < a[y] for x, y, _ in H) else 0) * others[0](a) * others[1](a)
             for a in itertools.permutations(range(n)))
    s1 = Fraction(0)
    for a in itertools.product(*d2):
        if set(a) != set(range(n)):
            continue
        if not all((a[x] < a[y]) if s else (a[x] <= a[y]) for x, y, s in c2):
            continue
        p = Fraction(1)
        for f in o2:
            p *= f(a)
        s1 += p
    return (z0, s0), (z1, s1)


def main():
    t0 = time.time()
    rng = random.Random(20261229)
    fails = 0
    N1, N2 = 300, 120
    for _ in range(N1):
        a, b = x1(rng, False)
        fails += a != b
    for _ in range(N2):
        a, b = x2(rng, False)
        fails += a != b
    det1 = sum(a != b for a, b in (x1(rng, True) for _ in range(N1)))
    det2 = sum(a != b for a, b in (x2(rng, True) for _ in range(N2)))
    print(f"X1 on {N1} instances, X2 on {N2} interval orders: {fails} failures")
    print(f"mutation M1 detected on {det1} of {N1} (X1) and {det2} of {N2} (X2)")
    ok = fails == 0 and det1 + det2 > 0
    print(f"time {time.time() - t0:.0f}s; [result] {'PASS' if ok else 'FAIL'}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
