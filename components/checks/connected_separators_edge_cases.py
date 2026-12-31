#!/usr/bin/env python3
# It tests the edge cases (all graphs with at most 4 vertices, samples with 5) of
# cor:connected-separators, rem:balanced-separators and the paragraphs on connected bisections and
# BCP_2 after cor:connected-partitions, in paper/main.tex.
# rem:balanced-separators is no longer in the paper; its checks are kept.
# Run with: python3 -I connected_separators_edge_cases.py
"""Exhaustive edge-case checks (all graphs on n<=4 vertices, plus n=5 samples)
for cor:connected-separators (both numbers),
rem:balanced-separators (inclusion-exclusion and the (A,U,B) triples),
and Block 1 (connected bisections with edge weights, BCP_2 with vertex
weights).  Coefficients are computed by enumerating assignments of the
constructions; comparison with direct counts from the definitions."""
import itertools, random
from collections import Counter
from fractions import Fraction
from math import factorial

def comps(vs, adj):
    vs = set(vs); seen = set(); out = []
    for v in sorted(vs):
        if v in seen: continue
        c = {v}; st = [v]; seen.add(v)
        while st:
            u = st.pop()
            for w in adj[u]:
                if w in vs and w not in seen:
                    seen.add(w); c.add(w); st.append(w)
        out.append(c)
    return out
def k(vs, adj): return len(comps(vs, adj))
def adjof(n, E):
    a = [set() for _ in range(n)]
    for u, v in E: a[u].add(v); a[v].add(u)
    return a
def all_graphs(n):
    P = list(itertools.combinations(range(n), 2))
    for mask in range(2 ** len(P)):
        yield [P[i] for i in range(len(P)) if mask >> i & 1]

rng = random.Random(7)
graphs = [(n, E) for n in range(1, 5) for E in all_graphs(n)]
graphs += [(5, [e for e in itertools.combinations(range(5), 2) if rng.random() < p]) for p in (0.2, 0.4, 0.6) for _ in range(6)]
cnt = Counter()
for n, E in graphs:
    adj = adjof(n, E); V = set(range(n))
    kap = [rng.randrange(3) for _ in range(n)]
    # first number: polynomial sum_U j^|U| j4^kappa(U) y1^k(G[U]) y2^k(G-U), U = {x_v=1}
    P = Counter()
    for bits in itertools.product((0, 1), repeat=n):
        U = [v for v in range(n) if bits[v]]
        P[(len(U), sum(kap[v] for v in U), k(U, adj), k(V - set(U), adj))] += 1
    D = Counter()
    for r in range(n + 1):
        for U in itertools.combinations(range(n), r):
            D[(r, sum(kap[v] for v in U), k(U, adj), k(V - set(U), adj))] += 1
    assert P == D; cnt['first number'] += 1
    # second number: u,w distinct nonadjacent; G3 = G + uw on x'
    for u, w in itertools.combinations(range(n), 2):
        if w in adj[u]: continue
        adj3 = adjof(n, E + [(u, w)])
        got = Counter()
        for bits in itertools.product((0, 1), repeat=n):
            if bits[u] or bits[w]: continue
            U = [v for v in range(n) if bits[v]]; R = V - set(U)
            k1, k2, k3 = k(U, adj), k(R, adj), k(R, adj3)
            if k1 == 1 and k2 >= 1 and k3 == k2 - 1:
                got[(len(U), sum(kap[v] for v in U))] += 1
        want = Counter()
        for r in range(1, n + 1):
            for U in itertools.combinations(sorted(V - {u, w}), r):
                if k(U, adj) != 1: continue
                cu = next(C for C in comps(V - set(U), adj) if u in C)
                if w not in cu: want[(r, sum(kap[v] for v in U))] += 1
        assert got == want, (n, E, u, w, got, want)
        cnt['second number'] += 1
        if not adj[u] or not adj[w]: cnt['second number, u or w isolated'] += 1
        if k(V, adj) > 1: cnt['second number, G disconnected'] += 1
    # remark: alpha-balanced, inclusion-exclusion with labels U, C_1..C_p, R
    for alpha in (Fraction(1, 3), Fraction(1, 2), Fraction(3, 4), Fraction(1, 10)):
        pmax = 0
        while (pmax + 1) * alpha < 1: pmax += 1
        tot = Counter()
        for p in range(pmax + 1):
            for lab in itertools.product(range(p + 2), repeat=n):  # 0=U, 1..p=C_i, p+1=R
                if any(lab[a] != 0 and lab[b] != 0 and lab[a] != lab[b] for a, b in E): continue
                U = [v for v in range(n) if lab[v] == 0]
                Cs = [[v for v in range(n) if lab[v] == i] for i in range(1, p + 1)]
                if k(U, adj) != 1 or any(k(C, adj) != 1 for C in Cs): continue
                if all(len(C) > alpha * n for C in Cs):
                    tot[(len(U), sum(kap[v] for v in U))] += Fraction((-1) ** p, factorial(p))
        got = Counter({a: int(b) for a, b in tot.items() if b != 0})
        assert all(b.denominator == 1 for b in tot.values())
        want = Counter()
        for r in range(1, n + 1):
            for U in itertools.combinations(range(n), r):
                if k(U, adj) == 1 and all(len(C) <= alpha * n for C in comps(V - set(U), adj)):
                    want[(r, sum(kap[v] for v in U))] += 1
        assert got == want, (alpha, n, E, got, want)
        cnt['remark, alpha'] += 1
    # remark: triples (A,U,B) by sizes; the number of separators is NOT this count
    trip = Counter(); seps = Counter()
    for lab in itertools.product(range(3), repeat=n):
        if any({lab[a], lab[b]} == {0, 2} for a, b in E): continue
        U = [v for v in range(n) if lab[v] == 1]
        if k(U, adj) != 1: continue
        a = lab.count(0); b = lab.count(2)
        trip[(len(U), a, b)] += 1
    for r in range(1, n + 1):
        for U in itertools.combinations(range(n), r):
            if k(U, adj) != 1: continue
            cs = comps(V - set(U), adj)
            ok = any(2 * sum(len(C) for i, C in enumerate(cs) if m >> i & 1) == n - r >= 2 for m in range(2 ** len(cs)))
            if ok: seps[r] += 1
    tsum = Counter()
    for (r, a, b), c in trip.items():
        if a == b >= 1: tsum[r] += c
    if tsum != seps: cnt['triples with |A|=|B|>=1 differ from separator count'] += 1
    assert set(tsum) == set(seps)  # same support, so the same least |U|
    # Block 1 (connected n only): bisections with edge weights, BCP_2 with vertex weights
    if k(V, adj) == 1 and n >= 2:
        we = {e: rng.randrange(3) for e in E}; wv = [rng.randrange(1, 4) for _ in range(n)]
        got = Counter(); bcp = set()
        for bits in itertools.product((0, 1), repeat=n):
            V1 = [v for v in range(n) if bits[v]]; V2 = [v for v in range(n) if not bits[v]]
            if k(V1, adj) + k(V2, adj) != 2: continue  # coefficient of y^2 in G' = 2 copies
            bcp.add(sum(wv[v] for v in V1))
            if len(V1) == n // 2:
                got[sum(we[(a, b)] for a, b in E if bits[a] != bits[b])] += 1
        want = Counter(); best = None; W = sum(wv)
        for r in range(1, n):
            for V1 in itertools.combinations(range(n), r):
                V2 = V - set(V1)
                if k(V1, adj) == 1 and k(V2, adj) == 1:
                    if r == n // 2: want[sum(we[(a, b)] for a, b in E if (a in V1) != (b in V1))] += 1
                    h = sum(wv[v] for v in V1); val = min(h, W - h)
                    best = val if best is None else max(best, val)
        assert got == want
        assert max((min(h, W - h) for h in bcp), default=None) == best
        cnt['block 1, connected G'] += 1
    if k(V, adj) == 2:
        # the y^2 coefficient also picks V1 = empty when G has two components
        cnt['block 1, G with 2 components (excluded by hypothesis)'] += 1
for key, c in sorted(cnt.items()): print(f'{key}: {c}')
print('all edge-case checks OK')
