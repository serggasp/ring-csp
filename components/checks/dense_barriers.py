"""Exhaustive checks on small instances.

Checked reductions (the paragraph after prop:dense in sec:lower of main.tex):
  B1 cor:tutte, simple graphs: the numbers of edge sets A by (k(A), |A|)
     determine sum_U z^(m - d(U)) through Z_G(2, z - 1) = sum_A 2^k(A) (z-1)^|A|,
     hence the numbers of cuts of each size.
  B2 cor:sigma-rho: G' = G plus a vertex u0 adjacent to every vertex,
     rho_{u0} empty, all other sigma and rho full (k = 0), costs d_{G'}(v);
     the numbers by (|U|, e(U), kappa(U)) of the connected U give the cut
     numbers of G through d_G(U - u0) = kappa(U) - 2 e(U) - n + |U| - 1.
  B3 cor:partitions (i) with j = 2, kappa^ne = 1, kappa^= = 0: the largest h
     with a nonzero count is the size of a maximum cut (G with an edge).
  B4 thm:arc-sets (i), oriented graphs without parallel arcs: the largest
     acyclic arc set has m - fas(H) arcs (fas by brute force over orders).

Mutation (run with --mutate): in B2 the shift -n + |U| - 1 is dropped.
Usage: python3 -I checks/dense_barriers.py [--mutate]
"""
import itertools
import random
import sys
from collections import Counter
from math import comb

random.seed(20261228)
MUTATE = '--mutate' in sys.argv


def components(vertices, edges):
    vertices = list(vertices)
    parent = {v: v for v in vertices}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in edges:
        if u in parent and v in parent:
            parent[find(u)] = find(v)
    return len({find(v) for v in vertices})


def cut_numbers(n, E):
    return Counter(sum((u in U) != (v in U) for u, v in E)
                   for k in range(n + 1)
                   for U in map(set, itertools.combinations(range(n), k)))


def random_graph(n, p):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < p]


def b1(trials=300):
    bad = 0
    for _ in range(trials):
        n = random.randint(1, 6)
        E = random_graph(n, random.random())
        m = len(E)
        N = Counter()
        for mask in range(1 << m):
            A = [E[i] for i in range(m) if mask >> i & 1]
            N[(components(range(n), A), len(A))] += 1
        # sum_A 2^k (z-1)^h as coefficients in z
        poly = [0] * (m + 1)
        for (k, h), c in N.items():
            for t in range(h + 1):
                poly[t] += c * 2 ** k * comb(h, t) * (-1) ** (h - t)
        cuts = cut_numbers(n, E)
        derived = Counter({m - t: poly[t] for t in range(m + 1) if poly[t]})
        bad += derived != cuts
    return bad


def b2(trials=300, mut=False):
    bad = 0
    for _ in range(trials):
        n = random.randint(1, 7)
        E = random_graph(n, random.random())
        u0 = n
        E2 = E + [(u0, v) for v in range(n)]
        deg = Counter(x for e in E2 for x in e)
        cnt = Counter()
        for k in range(n + 1):
            for Up in itertools.combinations(range(n), k):
                U = set(Up) | {u0}   # rho_{u0} empty forces u0 into U
                if components(U, E2) != 1:
                    continue
                kap = sum(deg[v] for v in U)
                e = sum(u in U and v in U for u, v in E2)
                cnt[(len(U), e, kap)] += 1
        derived = Counter()
        for (s, e, kap), c in cnt.items():
            shift = 0 if mut else -n + s - 1
            derived[kap - 2 * e + shift] += c
        bad += derived != cut_numbers(n, E)
    return bad


def b3(trials=300):
    bad = 0
    for _ in range(trials):
        n = random.randint(2, 7)
        E = random_graph(n, random.random())
        if not E:
            continue
        hs = Counter()
        for k in range(1, n):
            for U in map(set, itertools.combinations(range(n), k)):
                if 0 in U:   # unordered partitions into 2 nonempty blocks
                    hs[sum((u in U) != (v in U) for u, v in E)] += 1
        bad += max(hs) != max(cut_numbers(n, E))
    return bad


def b4(trials=300):
    bad = 0
    for _ in range(trials):
        n = random.randint(1, 5)
        A = []
        for u in range(n):
            for v in range(u + 1, n):
                x = random.random()
                if x < 0.35:
                    A.append((u, v))
                elif x < 0.7:
                    A.append((v, u))
        m = len(A)
        fas = min(sum(pos[u] > pos[v] for u, v in A)
                  for perm in itertools.permutations(range(n))
                  for pos in [{w: i for i, w in enumerate(perm)}])
        best = 0
        for mask in range(1 << m):
            S = [A[i] for i in range(m) if mask >> i & 1]
            # acyclic iff some order has no backward arc of S
            if any(all(p.index(u) < p.index(v) for u, v in S)
                   for p in itertools.permutations(range(n))):
                best = max(best, len(S))
        bad += best != m - fas
    return bad


if __name__ == "__main__":
    if MUTATE:
        bad = b2(mut=True)
        print(f"mutation shift in B2: {bad} failures")
        print("ALL MUTATIONS DETECTED" if bad else "MUTATION NOT DETECTED")
        sys.exit(0 if bad else 1)
    res = {'B1': b1(), 'B2': b2(), 'B3': b3(), 'B4': b4()}
    print(", ".join(f"{k}: {v} failures" for k, v in res.items()))
    ok = not any(res.values())
    print("ALL PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
