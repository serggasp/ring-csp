#!/usr/bin/env python3
# It tests the reductions in the proof of cor:connected-separators and in the paragraph on
# connected bisections and BCP_2 after cor:connected-partitions, in
# paper/main.tex; parts (d) and (d') test the remark on balanced
# separators, rem:balanced-separators, which is no longer in the paper.
# Run with: python3 -I connected_separators.py
"""Brute-force checks for cor:connected-separators.

Each check builds, on small random graphs, the polynomial of
prop:several-graphs of main.tex (sum over assignments of the product of the
constraint values times y_1^{k_1} ... y_t^{k_t}) by enumerating assignments,
reads off the coefficient named in the note, and compares it with a direct
count from the definition of the problem.  Constraint values are monomials in
formal variables (j, j_4, ...), stored as exponent vectors; an assignment with
a zero constraint value contributes nothing and is skipped by listing, for
every vertex, only the local assignments with nonzero value.  This checks the
combinatorial identities of the reductions, not the theorems of main.tex.

Run:  python3 -I check_connected_separators.py
"""
import itertools
import random
from collections import Counter
from fractions import Fraction
from math import factorial


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def components(vs, adj):
    vs = set(vs)
    seen, comps = set(), []
    for v in sorted(vs):
        if v in seen:
            continue
        comp, stack = {v}, [v]
        seen.add(v)
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w in vs and w not in seen:
                    seen.add(w)
                    comp.add(w)
                    stack.append(w)
        comps.append(comp)
    return comps


def k(vs, adj):
    return len(components(vs, adj))


def poly(n, local, graphs, edge_factor=None):
    """Polynomial of prop:several-graphs.

    local[v]: list of (bits, monomial) for the nonzero values of the vertex
      constraint of v on its variables x_{v,0..b-1}.
    graphs: list of (adj, idx): vertex v of this graph carries x_{v,idx}.
    edge_factor(bits_per_vertex): None for value 0 (a violated clause or a
      zero edge-constraint value), else a monomial to multiply by.
    Returns Counter keyed by (monomial, (k_1, ..., k_t)).
    """
    P = Counter()
    for choice in itertools.product(*local):
        bits = [c[0] for c in choice]
        mono = [sum(c[1][i] for c in choice) for i in range(len(choice[0][1]))]
        if edge_factor is not None:
            extra = edge_factor(bits)
            if extra is None:
                continue
            mono = [a + b for a, b in zip(mono, extra)] + list(extra[len(mono):])
        ks = tuple(k([v for v in range(n) if bits[v][idx]], adj)
                   for adj, idx in graphs)
        P[(tuple(mono), ks)] += 1
    return P


def random_graph(n, p, rng):
    return [(u, v) for u, v in itertools.combinations(range(n), 2)
            if rng.random() < p]


def connected_random_graph(n, p, rng):
    while True:
        E = random_graph(n, p, rng)
        if k(range(n), adjacency(n, E)) == 1:
            return E


rng = random.Random(20261226)
SIZES = [5, 6, 7]
PROBS = [0.3, 0.5, 0.7]

# ---------------------------------------------------------------- (a)
# Connected s-t vertex separators by size and cost: three graphs
# G (x_v), G (x'_v), G+st (x'_v); coefficient sum_{a>=1} j^s j_4^h y1 y2^a y3^{a-1}.
cnt_a = nz_a = 0
for n in SIZES:
    for p in PROBS:
        for _ in range(4):
            E = random_graph(n, p, rng)
            adj = adjacency(n, E)
            kap = [rng.randrange(4) for _ in range(n)]
            for s, t in itertools.combinations(range(n), 2):
                adj3 = adjacency(n, E + [(s, t)])
                local = []
                for v in range(n):
                    if v in (s, t):
                        local.append([((0, 1), (0, 0))])
                    else:
                        local.append([((1, 0), (1, kap[v])), ((0, 1), (0, 0))])
                P = poly(n, local, [(adj, 0), (adj, 1), (adj3, 1)])
                got = Counter()
                for (mono, (k1, k2, k3)), c in P.items():
                    if k1 == 1 and k2 >= 1 and k3 == k2 - 1:
                        got[mono] += c
                want = Counter()
                rest = [v for v in range(n) if v not in (s, t)]
                for r in range(1, len(rest) + 1):
                    for S in itertools.combinations(rest, r):
                        if k(S, adj) != 1:
                            continue
                        comps = components(set(range(n)) - set(S), adj)
                        cs = next(C for C in comps if s in C)
                        if t not in cs:
                            want[(r, sum(kap[v] for v in S))] += 1
                assert got == want, (n, E, s, t, got, want)
                if t in adj[s]:
                    assert not got
                cnt_a += 1
                nz_a += bool(want)
print(f"(a) connected s-t separators, three graphs: {cnt_a} (graph, s, t) cases OK, {nz_a} with a nonzero count")

# (a') the same numbers from labels A/S/B, clauses forbidding A-B edges,
# graphs G (S-variables) and G (A-variables); coefficient y_S y_A, s in A, t in B.
cnt = 0
for n in [5, 6]:
    for p in PROBS:
        for _ in range(3):
            E = random_graph(n, p, rng)
            adj = adjacency(n, E)
            s, t = 0, n - 1
            A_, S_, B_ = (1, 0, 0), (0, 1, 0), (0, 0, 1)
            local = []
            for v in range(n):
                if v == s:
                    local.append([(A_, (0,))])
                elif v == t:
                    local.append([(B_, (0,))])
                else:
                    local.append([(A_, (0,)), (S_, (1,)), (B_, (0,))])

            def ef(bits, E=E):
                for u, v in E:
                    if (bits[u][0] and bits[v][2]) or (bits[u][2] and bits[v][0]):
                        return None
                return (0,)
            P = poly(n, local, [(adj, 1), (adj, 0)], ef)
            got = Counter()
            for (mono, (kS, kA)), c in P.items():
                if kS == 1 and kA == 1:
                    got[mono[0]] += c
            want = Counter()
            rest = list(range(1, n - 1))
            for r in range(1, len(rest) + 1):
                for S in itertools.combinations(rest, r):
                    if k(S, adj) == 1:
                        cs = next(C for C in components(set(range(n)) - set(S), adj) if s in C)
                        if t not in cs:
                            want[r] += 1
            assert got == want, (n, E, got, want)
            cnt += 1
print(f"(a') connected s-t separators, labels A/S/B: {cnt} graphs OK")

# ---------------------------------------------------------------- (b)
# Connected vertex cuts and (k,l)-cuts: graphs G (x_v), G (x'_v);
# coefficient j^s j_4^h y1^k y2^l.
cnt_b = 0
for n in SIZES:
    for p in PROBS:
        for _ in range(4):
            E = random_graph(n, p, rng)
            adj = adjacency(n, E)
            kap = [rng.randrange(4) for _ in range(n)]
            local = [[((1, 0), (1, kap[v])), ((0, 1), (0, 0))] for v in range(n)]
            P = poly(n, local, [(adj, 0), (adj, 1)])
            got = Counter()
            for (mono, (k1, k2)), c in P.items():
                got[(mono, k1, k2)] += c
            want = Counter()
            for r in range(0, n + 1):
                for S in itertools.combinations(range(n), r):
                    want[((r, sum(kap[v] for v in S)), k(S, adj),
                          k(set(range(n)) - set(S), adj))] += 1
            assert got == want
            # minimum connected vertex cut size from the coefficients
            sizes = [mono[0] for (mono, k1, k2), c in got.items() if k1 == 1 and k2 >= 2 and c]
            direct = [r for r in range(1, n + 1) for S in itertools.combinations(range(n), r)
                      if k(S, adj) == 1 and k(set(range(n)) - set(S), adj) >= 2]
            assert (min(sizes) if sizes else None) == (min(direct) if direct else None)
            cnt_b += 1
print(f"(b) connected vertex cuts and (k,l)-cuts by size and cost: {cnt_b} graphs OK")

# ---------------------------------------------------------------- (c)
# Connected bisections by cut size (cor:connected-partitions, r=2) and BCP_2
# with vertex weights (vertex value j_1^{w_v} on side 1).
cnt_c = nz_c = 0
for n in SIZES:
    for p in PROBS:
        for _ in range(4):
            E = connected_random_graph(n, p, rng)
            adj = adjacency(n, E)
            w = [rng.randrange(1, 6) for _ in range(n)]
            # monomial: (|V1|, |V2|, w(V1)); edge factor adds the cut count j_0
            local = [[((1, 0), (1, 0, w[v])), ((0, 1), (0, 1, 0))] for v in range(n)]

            def ef(bits, E=E):
                return (0, 0, 0, sum(1 for u, v in E if bits[u] != bits[v]))
            P = poly(n, local, [(adj, 0), (adj, 1)], ef)
            # G' = two disjoint copies of G, so k(G') = k_1 + k_2
            s1, s2 = n // 2, n - n // 2
            got, bcp = Counter(), set()
            for (mono, (k1, k2)), c in P.items():
                if k1 + k2 == 2:
                    if (mono[0], mono[1]) == (s1, s2):
                        got[mono[3]] += c
                    bcp.add(mono[2])
            want, best = Counter(), None
            W = sum(w)
            for r in range(1, n):
                for V1 in itertools.combinations(range(n), r):
                    V2 = set(range(n)) - set(V1)
                    if k(V1, adj) == 1 and k(V2, adj) == 1:
                        if r == s1:
                            want[sum(1 for u, v in E if (u in V1) != (v in V1))] += 1
                        val = min(sum(w[v] for v in V1), W - sum(w[v] for v in V1))
                        best = val if best is None else max(best, val)
            assert got == want, (n, E, got, want)
            if got:
                assert min(got) == min(want) and max(got) == max(want)
            bcp_val = max((min(h, W - h) for h in bcp), default=None)
            assert bcp_val == best, (bcp_val, best)
            cnt_c += 1
            nz_c += bool(want)
print(f"(c) connected bisections by cut size and BCP_2 with weights: {cnt_c} connected graphs OK, {nz_c} with a connected bisection")

# ---------------------------------------------------------------- (d)
# alpha-balanced connected separators: S nonempty, G[S] connected, every
# component of G-S has at most alpha*n vertices.  Inclusion-exclusion over
# ordered tuples (C_1..C_p) of distinct components with |C_i| > alpha*n:
#   count = sum_{p} (-1)^p N_p / p!,  p < 1/alpha,
# N_p from labels S, C_1..C_p, R, clauses forbidding edges between different
# non-S labels, graphs G (S) and G (C_i), coefficient y_S y_{C_1} ... y_{C_p}.
cnt_d = nz_d = 0
for alpha in [Fraction(1, 2), Fraction(2, 3), Fraction(2, 5), Fraction(1, 3), Fraction(1, 4)]:
    pmax = 0
    while (pmax + 1) * alpha < 1:
        pmax += 1
    for n in [5, 6, 7]:
        for p in PROBS:
            for _ in range(2):
                E = random_graph(n, p, rng)
                adj = adjacency(n, E)
                kap = [rng.randrange(3) for _ in range(n)]
                total = Counter()
                for q in range(pmax + 1):
                    L = q + 2  # labels: 0 = S, 1..q = C_i, q+1 = R
                    local = []
                    for v in range(n):
                        opts = []
                        for lab in range(L):
                            bits = tuple(1 if i == lab else 0 for i in range(L))
                            mono = [0] * (2 + q)
                            if lab == 0:
                                mono[0], mono[1] = 1, kap[v]
                            elif lab <= q:
                                mono[1 + lab] = 1
                            opts.append((bits, tuple(mono)))
                        local.append(opts)

                    def ef(bits, E=E, L=L, q=q):
                        for u, v in E:
                            lu, lv = bits[u].index(1), bits[v].index(1)
                            if lu != 0 and lv != 0 and lu != lv:
                                return None
                        return (0,) * (2 + q)
                    graphs = [(adj, 0)] + [(adj, i) for i in range(1, q + 1)]
                    P = poly(n, local, graphs, ef)
                    for (mono, ks), c in P.items():
                        if all(x == 1 for x in ks) and all(sz > alpha * n for sz in mono[2:]):
                            total[(mono[0], mono[1])] += Fraction((-1) ** q * c, factorial(q))
                got = Counter({key: int(val) for key, val in total.items() if val != 0})
                assert all(val.denominator == 1 for val in total.values())
                want = Counter()
                for r in range(1, n + 1):
                    for S in itertools.combinations(range(n), r):
                        if k(S, adj) == 1 and all(len(C) <= alpha * n for C in
                                                  components(set(range(n)) - set(S), adj)):
                            want[(r, sum(kap[v] for v in S))] += 1
                assert got == want, (alpha, n, E, got, want)
                cnt_d += 1
                nz_d += bool(want) and any(key[0] < n for key in want)
print(f"(d) alpha-balanced connected separators by size and cost, inclusion-exclusion: {cnt_d} cases OK, {nz_d} with a separator S != V")

# (d') separations (A,S,B) with G[S] connected, no A-B edge: counts by
# (|S|, |A|, |B|); least |S| with 1 <= |A|,|B| <= beta*n, and with |A| = |B|.
cnt = 0
for n in [5, 6, 7]:
    for p in PROBS:
        for _ in range(3):
            E = random_graph(n, p, rng)
            adj = adjacency(n, E)
            A_, S_, B_ = (1, 0, 0), (0, 1, 0), (0, 0, 1)
            local = [[(A_, (0, 1, 0)), (S_, (1, 0, 0)), (B_, (0, 0, 1))] for _ in range(n)]

            def ef(bits, E=E):
                for u, v in E:
                    if (bits[u][0] and bits[v][2]) or (bits[u][2] and bits[v][0]):
                        return None
                return (0, 0, 0)
            P = poly(n, local, [(adj, 1)], ef)
            got = Counter()
            for (mono, (kS,)), c in P.items():
                if kS == 1:
                    got[mono] += c
            want = Counter()
            for lab in itertools.product(range(3), repeat=n):
                A = [v for v in range(n) if lab[v] == 0]
                S = [v for v in range(n) if lab[v] == 1]
                B = [v for v in range(n) if lab[v] == 2]
                if S and k(S, adj) == 1 and not any(
                        (u in A and v in B) or (u in B and v in A) for u, v in E):
                    want[(len(S), len(A), len(B))] += 1
            assert got == want
            for beta in [Fraction(1, 2), Fraction(2, 3)]:
                ok = [m[0] for m, c in got.items() if c and 1 <= m[1] <= beta * n and 1 <= m[2] <= beta * n]
                d = []
                for r in range(1, n + 1):
                    for S in itertools.combinations(range(n), r):
                        if k(S, adj) != 1:
                            continue
                        comps = components(set(range(n)) - set(S), adj)
                        for mask in range(2 ** len(comps)):
                            a = sum(len(C) for i, C in enumerate(comps) if mask >> i & 1)
                            b = n - r - a
                            if 1 <= a <= beta * n and 1 <= b <= beta * n:
                                d.append(r)
                                break
                assert (min(ok) if ok else None) == (min(d) if d else None)
            bis = [m[0] for m, c in got.items() if c and m[1] == m[2] >= 1]
            dbis = [r for r in range(1, n + 1) for S in itertools.combinations(range(n), r)
                    if k(S, adj) == 1 and any(
                        sum(len(C) for i, C in enumerate(comps) if mask >> i & 1) * 2 == n - r >= 2
                        for comps in [components(set(range(n)) - set(S), adj)]
                        for mask in range(2 ** len(comps)))]
            assert (min(bis) if bis else None) == (min(dbis) if dbis else None)
            cnt += 1
print(f"(d') separations (A,S,B) with connected S, balanced and bisector versions: {cnt} graphs OK")
print("all checks OK")
