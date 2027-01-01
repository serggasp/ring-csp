#!/usr/bin/env python3
"""Check F1b of sec:own-encoding (main.tex): lemmas enc:kruskal and enc:count.

Tiny structures as in enc:def-normal and enc:def-copy-fixed (n <= 4 tasks,
tie ranks injective into {0,..,3}, so D_iota = 2, D_val in {1,2}, so
D <= 4, and D_val = 3, D = 5, for n <= 3, where 2^F > 1 occurs; random arcs, test pairs of random order-invariant 0/1 constraints,
a task bot with domain {0} and test pairs (bot,u) for u in U).  For every
field f passing the direction checks (all of them for the smaller
structures, a random sample biased towards true fields for the larger
ones) we test, with the naming "least vertex of the component of T^{>e}":
  B1  for every spanning tree T of Gamma containing the copy edges, all
      tree tests hold exactly if T = T* (the Kruskal tree);
  B2  T* contains the copy edges, and for every digit j the components of
      T*_{>j} are those of Gamma_{>j};
  B3  the number of assignments extending f (the literal definition of
      enc:def-copy-fixed, checked against every assignment) is 2^F(f,T*)
      if (f,T*) is pin-consistent and 0 otherwise;
  B4  every extension satisfies every arc (comparison), has product of the
      further constraints varpi(f) and restriction a_U(f) to U.
Mutations (each must be detected):
  M1  bound records allowed without the bit condition of enc:def-copy-fixed:
      B3 fails;
  M2  a naming that is not injective (constant): B1 fails.
Run: python3 -I checks/f1_kruskal_count.py   Prints "[result] PASS" or "FAIL".
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f1_common import Structure, order_type  # noqa: E402

SEED = 20261229
FAILS = []


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


def value_fn(c, a):
    sc, data = c[1], c[2]
    return data.get(order_type([a[x] for x in sc]), 0)


def random_structure(rnd, n, Dval, nitems_max):
    vmax = (1 << Dval) - 1
    iota = rnd.sample(range(4), n)
    doms = []
    for v in range(n):
        lo = rnd.randint(0, vmax)
        hi = rnd.randint(lo, min(vmax, lo + (2 if Dval < 3 else 7)))
        doms.append((lo, hi))
    bot = None
    U = []
    if rnd.random() < 0.6:
        bot = 0
        doms[0] = (0, 0)
        U = [v for v in range(1, n) if rnd.random() < 0.5]
        for u in U:
            doms[u] = (0, 1)
    further, tests, arcs = [], [], []
    budget = nitems_max - len(U)
    while budget > 0:
        r = rnd.random()
        x, y = rnd.sample(range(n), 2)
        if r < 0.45:
            arcs.append((x, y))
            budget -= 1
        else:
            if iota[x] > iota[y]:
                x, y = y, x
            data = {}
            for t in itertools.product(range(2), repeat=2):
                if t == order_type(t):
                    data[t] = int(rnd.random() < 0.7)
            further.append(('oi', (x, y), data))
            tests.append((x, y, len(further) - 1))
            budget -= 1
    for u in U:
        tests.append((bot, u, None))
    return Structure(n, doms, iota, Dval, 2, arcs, tests, further, bot, U)


def check_field(S, f, trees, do_trees=True, naming='least', assigns=None):
    T = S.kruskal(f)
    if do_trees:
        for T2 in trees:
            if S.tree_tests(f, T2, naming) != (T2 == T):
                fail("B1 tree tests (naming %s)" % naming)
                return False
    if naming != 'least':
        return True
    if not set(S.copy_idx) <= T:
        fail("B2 copy edges")
    for j in range(1, S.D + 1):
        a = S.comps([k for k in T if S.weight(f, k) > j])
        b = S.comps([k for k in range(S.M1) if S.weight(f, k) > j])
        pa = {}
        for x in range(S.nv):
            if pa.setdefault(a[x], b[x]) != b[x]:
                fail("B2 components")
        if len(set(a)) != len(set(b)):
            fail("B2 components count")
    ext = [a for a in assigns if S.extends(a, f)]
    pc, F = S.pin_consistent_and_F(f, T)
    want = (1 << F) if pc else 0
    if len(ext) != want:
        fail("B3 count %d vs %s (pc=%s F=%s) f=%s" % (len(ext), want, pc, F, f))
        return False
    if ext:
        vp, au = S.varpi(f, value_fn), S.aU(f)
        for a in ext:
            if any(not (S.key(x, a[x]) < S.key(y, a[y])) for x, y in S.arcs):
                fail("B4 arcs")
            if any(a[x] > a[y] for x, y in S.arcs):
                fail("B4 arc values")
            p = 1
            for c in S.further:
                p *= value_fn(c, {x: a[x] for x in c[1]})
            if p != vp:
                fail("B4 varpi")
            if tuple(a[u] for u in S.U) != au:
                fail("B4 a_U")
    return True


def main():
    rnd = random.Random(SEED)
    stats = dict(structures=0, fields=0, nonzero=0, trees=0, multi=0)
    configs = [(2, 1, 2, True), (2, 2, 2, True), (3, 1, 2, True), (3, 2, 1, True),
               (4, 1, 3, False), (4, 2, 3, False),
               (2, 3, 1, True), (3, 3, 2, False)]
    for n, Dval, nitems, exhaustive in configs:
        for rep in range(6 if exhaustive else 10):
            S = random_structure(rnd, n, Dval, nitems)
            trees = list(S.spanning_trees())
            assigns = list(S.assignments())
            stats['structures'] += 1
            if exhaustive:
                fields = list(S.all_fields())
            else:
                fields = []
                truef = [S.field_of(a) for a in assigns]
                for _ in range(300):
                    if rnd.random() < 0.5 and truef:
                        f = rnd.choice(truef)
                        it, bd = list(f[0]), list(f[1])
                        if rnd.random() < 0.5 and it:
                            i = rnd.randrange(len(it))
                            it[i] = rnd.choice(S.item_choices(i))
                        f = (tuple(it), tuple(bd))
                    else:
                        f = (tuple(rnd.choice(S.item_choices(i)) for i in range(len(S.items))),
                             tuple(rnd.choice(S.allowed_bounds(v)) for v in range(S.n)))
                    if any(S.items[i][2] == 'arc' and f[0][i][1] for i in range(len(S.items))):
                        continue
                    fields.append(f)
            for idx, f in enumerate(fields):
                do_trees = exhaustive and (idx % 7 == 0) or (not exhaustive)
                check_field(S, f, trees, do_trees, assigns=assigns)
                stats['fields'] += 1
                stats['trees'] += len(trees) if do_trees else 0
                e = sum(1 for a in assigns if S.extends(a, f))
                stats['nonzero'] += e > 0
                stats['multi'] += e > 1
    print("structures %(structures)d, fields %(fields)d (with extensions %(nonzero)d, "
          "with more than one %(multi)d), tree-test evaluations %(trees)d" % stats)
    nf = len(FAILS)
    # M1: bound records without the bit condition
    det1 = False
    rnd = random.Random(SEED + 7)
    for _ in range(20):
        S = random_structure(rnd, 2, 2, 2)
        assigns = list(S.assignments())
        for f in S.all_fields(check_allowed=False):
            if any(S.items[i][2] == 'arc' and f[0][i][1] for i in range(len(S.items))):
                continue
            T = S.kruskal(f)
            ext = sum(1 for a in assigns if S.extends(a, f))
            pc, F = S.pin_consistent_and_F(f, T)
            if ext != ((1 << F) if pc else 0):
                det1 = True
                break
        if det1:
            break
    # M2: non-injective naming
    det2 = False
    rnd = random.Random(SEED + 8)
    for _ in range(20):
        S = random_structure(rnd, 3, 1, 2)
        trees = list(S.spanning_trees())
        for f in itertools.islice(S.all_fields(), 0, 2000, 37):
            T = S.kruskal(f)
            if any(S.tree_tests(f, T2, 'broken') != (T2 == T) for T2 in trees):
                det2 = True
                break
        if det2:
            break
    print("mutation M1 (bound records without bit condition) detected:", det1)
    print("mutation M2 (non-injective naming) detected:", det2)
    ok = nf == 0 and det1 and det2 and stats['multi'] > 0
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
