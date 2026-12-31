#!/usr/bin/env python3
"""Check G1a of sec:own-encoding (main.tex): lemma enc:strip (the strip of dense comparisons).

Random digraphs E' (the arcs of a normal form, read on keys) on n <= 7
tasks, domains of size at most 4 (values 0..3), tie ranks a random
permutation, keys val * 2^{D_iota} + iota(v), Delta_s in {1, 2}.  All strip
branches of enc:def-strip are enumerated (every task of V_hi and every key
allowed at it, in every round).  Verified:
  (i)   every assignment satisfying every arc has its keys in the final
        intervals of exactly one strip branch and satisfies its final arc set;
  (ii)  every assignment with keys in the final intervals of a branch that
        satisfies its final arc set satisfies every arc;
  (iii) final in- and out-degrees <= Delta_s; fewer than n/Delta_s forward and
        fewer than n/Delta_s backward rounds;
  (iv)  the number of strip branches is at most (n+1)^2 (n 2^D)^{2n/Delta_s}.
Mutation (must be detected): the upper bounds on V_hi \\ {v*} of a forward
round are omitted; some assignment then lies in two branches.
Run: python3 -I checks/g1_a_strip.py   Prints "[result] PASS"/"FAIL".
"""
import itertools
import random
import sys

SEED = 20261228


def clog2(x):
    return (x - 1).bit_length()


class Inst:
    def __init__(self, rnd, n, Delta):
        self.n, self.Delta = n, Delta
        self.Dio = max(1, clog2(n))
        self.Dval = 2
        self.D = self.Dval + self.Dio
        order = list(range(n))
        rnd.shuffle(order)
        self.iota = [None] * n
        tie = list(range(n)) if rnd.random() < 0.7 else rnd.sample(range(n), n)
        for r, v in enumerate(order):
            self.iota[v] = tie[r]
        self.doms = []
        for _ in range(n):
            lo = rnd.randint(0, 3)
            hi = min(3, lo + rnd.randint(0, 3))
            self.doms.append((lo, hi))
        # random arcs, mostly along a random order so that solutions exist
        arcs = set()
        p = rnd.choice([0.3, 0.5, 0.7])
        for a in range(n):
            for b in range(a + 1, n):
                if rnd.random() < p:
                    x, y = order[a], order[b]
                    if rnd.random() < 0.05:
                        x, y = y, x
                    arcs.add((x, y))
        self.arcs = frozenset(arcs)

    def key(self, v, val):
        return (val << self.Dio) + self.iota[v]

    def alpha(self, v):
        return self.key(v, self.doms[v][0])

    def omega(self, v):
        return self.key(v, self.doms[v][1])

    def allowed(self, v, iv):
        lo, hi = iv
        return [self.key(v, x) for x in range(4)
                if lo <= self.key(v, x) <= hi]


def branches(I, mutate=False):
    """All strip branches: list of (final intervals, final arcs, #fwd, #bwd)."""
    out = []
    top = (1 << I.D) - 1

    def rec(iv, E, phase, nf, nb):
        if phase == 'fwd':
            deg = {v: 0 for v in range(I.n)}
            for x, y in E:
                deg[x] += 1
        else:
            deg = {v: 0 for v in range(I.n)}
            for x, y in E:
                deg[y] += 1
        X = [v for v in range(I.n) if deg[v] > I.Delta]
        if not X:
            if phase == 'fwd':
                rec(iv, E, 'bwd', nf, nb)
            else:
                out.append((tuple(iv), E, nf, nb))
            return
        for vs in X:
            for ks in I.allowed(vs, iv[vs]):
                new = list(iv)
                new[vs] = (ks, ks)
                if phase == 'fwd':
                    nbrs = {y for x, y in E if x == vs}
                    if not mutate:
                        for u in X:
                            if u != vs:
                                new[u] = (new[u][0], min(new[u][1], ks - 1))
                    for t in nbrs:
                        new[t] = (max(new[t][0], ks + 1), new[t][1])
                    E2 = frozenset((x, y) for x, y in E if not (x in X and y in nbrs))
                else:
                    nbrs = {x for x, y in E if y == vs}
                    for u in X:
                        if u != vs:
                            new[u] = (max(new[u][0], ks + 1), new[u][1])
                    for t in nbrs:
                        new[t] = (new[t][0], min(new[t][1], ks - 1))
                    E2 = frozenset((x, y) for x, y in E if not (x in nbrs and y in X))
                if all(I.allowed(v, new[v]) for v in range(I.n)):
                    rec(new, E2, phase, nf + (phase == 'fwd'), nb + (phase == 'bwd'))

    rec([(I.alpha(v), I.omega(v)) for v in range(I.n)], I.arcs, 'fwd', 0, 0)
    return out


def check(I, mutate=False):
    """Returns (ok, nonempty, multi) where multi: some assignment in >1 branch."""
    B = branches(I, mutate)
    ok = True
    multi = False
    sat_count = 0
    for vals in itertools.product(*[range(lo, hi + 1) for lo, hi in I.doms]):
        k = [I.key(v, vals[v]) for v in range(I.n)]
        sat = all(k[x] < k[y] for x, y in I.arcs)
        inside = [b for b in B if all(b[0][v][0] <= k[v] <= b[0][v][1] for v in range(I.n))]
        if sat:
            sat_count += 1
            if len(inside) != 1:
                if len(inside) > 1:
                    multi = True
                ok = False
            elif not all(k[x] < k[y] for x, y in inside[0][1]):
                ok = False
        for b in inside:
            if all(k[x] < k[y] for x, y in b[1]) and not sat:
                ok = False          # (ii) fails
    for iv, E, nf, nb in B:
        outd = [sum(1 for x, y in E if x == v) for v in range(I.n)]
        ind = [sum(1 for x, y in E if y == v) for v in range(I.n)]
        if max(outd) > I.Delta or max(ind) > I.Delta:
            ok = False
        if not (nf < I.n / I.Delta and nb < I.n / I.Delta):
            ok = False
    if len(B) > (I.n + 1) ** 2 * (I.n * 2 ** I.D) ** (2 * I.n / I.Delta):
        ok = False
    return ok, sat_count, multi, len(B), max((b[2] + b[3] for b in B), default=0)


def main():
    rnd = random.Random(SEED)
    n_inst = fails = with_rounds = 0
    tot_sat = 0
    maxbr = 0
    for trial in range(4000):
        n = rnd.randint(3, 7)
        Delta = rnd.choice([1, 2])
        I = Inst(rnd, n, Delta)
        ok, ns, multi, nb, mr = check(I)
        n_inst += 1
        tot_sat += ns
        maxbr = max(maxbr, nb)
        with_rounds += mr > 0
        if not ok:
            fails += 1
            print("  FAIL instance", trial, I.arcs, I.doms)
    print("instances %d, with strip rounds %d, satisfying assignments %d, "
          "most branches %d, failures %d" % (n_inst, with_rounds, tot_sat, maxbr, fails))
    rnd = random.Random(SEED + 1)
    det = False
    for trial in range(400):
        I = Inst(rnd, rnd.randint(4, 7), rnd.choice([1, 2]))
        ok, ns, multi, nb, mr = check(I, mutate=True)
        if multi:
            det = True
            break
    print("mutation 'no upper bounds on X minus v*' detected (assignment in two branches):", det)
    good = fails == 0 and det and with_rounds > 1000 and tot_sat > 10000
    print("[result]", "PASS" if good else "FAIL")
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
