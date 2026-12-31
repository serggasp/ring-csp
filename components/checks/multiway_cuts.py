#!/usr/bin/env python3
r"""Brute-force checks for the multiway cuts of cor:connected-separators (second number, a set T
of p >= 2 terminals) and cor:edge-multiway-cuts (paper/main.tex).

Part A (the claim in the proof of cor:connected-separators).  For every graph J on at most five
vertices and every set T = {t_1, ..., t_p} of p >= 2 of its vertices (in every order), adding the
path t_1 t_2 ... t_p lowers the number of components by at most p - 1, with equality exactly if the
vertices of T lie in p different components of J.

Part B (cor:connected-separators, second number).  For every simple graph G on at most five
vertices, every set T of p >= 2 pairwise nonadjacent vertices and random vertex costs, the
polynomial of thm:components for the instance of the proof (variables x_v, x'_v with the vertex
constraints, G_1 = G with x, G_2 = G with x', G_3 = G plus the path through T with x', the size and
cost recorded as exponents of j and j') is built from its definition by enumerating assignments;
the sum over c of the coefficients of y_1^a y_2^c y_3^(c-p+1) is compared with a direct count of
the sets U in V(G) \ T by size, cost and number of components of G[U] whose complement separates
the terminals pairwise.

Part C (cor:edge-multiway-cuts).  For random multigraphs with loops and parallel edges on at most
four vertices and at most six edges and random edge costs, the same comparison on the subdivided
graph G' (vertices of G forced selected, G_1 = G', G_2 = G' plus the path through T), with the
direct count of the edge sets F by size and cost for which T lies in p different components of
(V, E \ F).

Part D: mutations that must be detected (c - p + 2 in place of c - p + 1; the path replaced by the
edge t_1 t_2 alone for p >= 3).

This checks the combinatorial identities of the reductions, not thm:components itself, whose
instances are tested by identities.py.

Run: python3 -I checks/multiway_cuts.py   (a few seconds; prints PASS or FAIL at the end)
"""
import itertools
import random
import sys
from collections import Counter


def components(vs, edges):
    vs = set(vs)
    parent = {v: v for v in vs}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for (a, b) in edges:
        if a in vs and b in vs:
            parent[find(a)] = find(b)
    return {v: find(v) for v in vs}


def k(vs, edges):
    return len(set(components(vs, edges).values()))


def separated(vs, edges, T):
    comp = components(vs, edges)
    return len({comp[t] for t in T}) == len(T)


def path(T):
    return [(T[i], T[i + 1]) for i in range(len(T) - 1)]


def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [pairs[i] for i in range(len(pairs)) if mask >> i & 1]


def part_a():
    cases = bad = 0
    for n in range(2, 6):
        for E in all_graphs(n):
            for p in range(2, n + 1):
                for T in itertools.permutations(range(n), p):
                    cases += 1
                    d = k(range(n), E) - k(range(n), E + path(list(T)))
                    sep = separated(range(n), E, T)
                    if d > p - 1 or (d == p - 1) != sep:
                        bad += 1
    return cases, bad


def node_poly(n, E, T, kappa, path_edges):
    """Component polynomial of the instance of the proof: key (s, h, k1, k2, k3)."""
    P = Counter()
    G3 = E + path_edges
    for bits in range(1 << n):
        U = [v for v in range(n) if bits >> v & 1]          # x_v = 1, so x'_v = 0
        if any(t in U for t in T):                           # vertex constraint of a terminal
            continue
        rest = [v for v in range(n) if not bits >> v & 1]   # x'_v = 1
        P[(len(U), sum(kappa[v] for v in U), k(U, E), k(rest, E), k(rest, G3))] += 1
    return P


def extract(P, p, shift=0):
    out = Counter()
    for (s, h, k1, k2, k3), c in P.items():
        if k3 == k2 - p + 1 + shift:
            out[(s, h, k1)] += c
    return out


def node_direct(n, E, T, kappa):
    out = Counter()
    for bits in range(1 << n):
        U = [v for v in range(n) if bits >> v & 1]
        if any(t in U for t in T):
            continue
        rest = [v for v in range(n) if not bits >> v & 1]
        if separated(rest, E, T):
            out[(len(U), sum(kappa[v] for v in U), k(U, E))] += 1
    return out


def part_b(rng, mutate=None):
    cases = bad = 0
    for n in range(2, 6):
        for E in all_graphs(n):
            adj = set(E) | {(b, a) for (a, b) in E}
            for p in range(2, n + 1):
                for T in itertools.combinations(range(n), p):
                    if any((a, b) in adj for a, b in itertools.combinations(T, 2)):
                        continue
                    T = list(T)
                    rng.shuffle(T)
                    kappa = [rng.randint(0, 3) for _ in range(n)]
                    pe = path(T) if mutate != "edge" else [(T[0], T[1])]
                    got = extract(node_poly(n, E, T, kappa, pe), p,
                                  1 if mutate == "shift" else 0)
                    if mutate == "edge" and p < 3:
                        continue
                    cases += 1
                    if got != node_direct(n, E, T, kappa):
                        bad += 1
    return cases, bad


def edge_case(rng, mutate=None):
    n = rng.randint(2, 4)
    m = rng.randint(0, 6)
    E = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]   # loops and parallel edges
    p = rng.randint(2, n) if mutate != "edge" else rng.randint(3, max(3, n))
    if p > n:
        return None
    T = rng.sample(range(n), p)
    kappa = [rng.randint(0, 3) for _ in range(m)]
    # subdivided graph G': vertices 0..n-1 of G and n+i for the edge i
    Gp = []
    for i, (a, b) in enumerate(E):
        Gp.append((a, n + i))
        if b != a:
            Gp.append((b, n + i))
    pe = path(T) if mutate != "edge" else [(T[0], T[1])]
    G2 = Gp + pe
    P = Counter()
    for bits in range(1 << m):
        kept = [n + i for i in range(m) if bits >> i & 1]   # x_e = 1: e not in F
        F = [i for i in range(m) if not bits >> i & 1]
        sel = list(range(n)) + kept
        P[(len(F), sum(kappa[i] for i in F), 0, k(sel, Gp), k(sel, G2))] += 1
    got = Counter()
    for (s, h, _, k1, k2), c in P.items():
        if k2 == k1 - p + 1 + (1 if mutate == "shift" else 0):
            got[(s, h)] += c
    want = Counter()
    for bits in range(1 << m):
        F = [i for i in range(m) if not bits >> i & 1]
        rest = [E[i] for i in range(m) if bits >> i & 1]
        if separated(range(n), rest, T):
            want[(len(F), sum(kappa[i] for i in F))] += 1
    return got == want


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261228)
    failures = []

    def report(name, cases, bad, expect_pass=True):
        if expect_pass:
            print(f"{name}: {cases} cases, {bad} failures", flush=True)
            if bad:
                failures.append(name)
        else:
            print(f"{name}: {cases} cases, detected on {bad}", flush=True)
            if bad == 0:
                failures.append(name)

    report("A path claim", *part_a())
    report("B cor:connected-separators, multiway cuts", *part_b(rng))
    res = [r for r in (edge_case(rng) for _ in range(3000)) if r is not None]
    report("C cor:edge-multiway-cuts", len(res), sum(1 for r in res if not r))
    report("D mutation: node, c-p+2", *part_b(rng, "shift"), expect_pass=False)
    report("D mutation: node, one path edge (p>=3)", *part_b(rng, "edge"), expect_pass=False)
    res = [r for r in (edge_case(rng, "shift") for _ in range(500)) if r is not None]
    report("D mutation: edge, c-p+2", len(res), sum(1 for r in res if not r), expect_pass=False)
    print("PASS" if not failures else "FAIL: " + "; ".join(failures))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
