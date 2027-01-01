#!/usr/bin/env python3
# It tests the instances in the proof of cor:successive-orderings (both parts) and the shellings
# remark after it, in paper/main.tex; it needs numpy.
# Letters used below: Proposition V = cor:successive-orderings.
# Run with: python3 -I successive_orderings.py
"""Brute-force check.

Checks the Ring CSP instance proposed for cor:successive-orderings (unrooted form, n shadows,
no fixed first vertex), its rooted form, and the st-numbering form, against definitions
evaluated by brute force over all linear orders:

  successive vertex ordering (SVO): every prefix induces a connected subgraph
                                    (checked by graph search, not by "earlier neighbour");
  bad vertex:  not first and before all its neighbours (Agrawal-Erturk-Louis, B_v);
  A_k:         number of linear orders with exactly k bad vertices;
  st-numbering: s first, t last, every other vertex has an earlier and a later neighbour.

Instance (unrooted), graph G on {0..n-1}:
  variables   a_v (v in V), c_v (v in V), bot                       (2n+1 variables)
  comparisons bot < a_v (all v); c_v < a_u (all v, u in N(v))
  constraints g_v(c_v, a_v, bot) = 1 if c_v = bot; w if c_v = a_v != bot; 0 otherwise,
              with w = y - 1
  claim       sum over surjections onto {0..n} satisfying the comparisons
              = sum_k A_k y^(k+1).
Two evaluations of the left side:
  (L) literal: enumerate all maps of the 2n+1 variables to {0..n}, keep the surjections that
      satisfy the comparisons (the statement of thm:order-csp), n <= 4;
  (I) inversion: Z(I^(q)) over all maps to {0..q-1} for q = 0..n+1, by exact elimination of
      each c_v, then the second identity of lem:surjections (the proof of thm:order-csp).
Also: published values (Stanley's and Gao-Peng's shelling formulas through line graphs; the
worked example of Agrawal-Erturk-Louis), rooted and st-numbering variants, mutation tests.
Run with: python3 -I successive_orderings.py
"""
import itertools
import random
from math import comb, factorial

import numpy as np


# ------------------------------------------------------------------ definitions (brute force)

def adj(n, edges):
    nb = [set() for _ in range(n)]
    for u, v in edges:
        nb[u].add(v)
        nb[v].add(u)
    return nb


def induced_connected(nb, verts):
    verts = set(verts)
    if not verts:
        return True
    start = next(iter(verts))
    seen, stack = {start}, [start]
    while stack:
        x = stack.pop()
        for z in nb[x]:
            if z in verts and z not in seen:
                seen.add(z)
                stack.append(z)
    return seen == verts


def brute(n, edges, first=None):
    """Return (number of SVOs by prefixes, [A_0, A_1, ...]) over orders (with given first)."""
    nb = adj(n, edges)
    svo = 0
    A = [0] * (n + 1)
    for order in itertools.permutations(range(n)):
        if first is not None and order[0] != first:
            continue
        if all(induced_connected(nb, order[:i]) for i in range(1, n + 1)):
            svo += 1
        pos = {v: i for i, v in enumerate(order)}
        bad = sum(1 for v in range(n) if pos[v] > 0 and all(pos[v] < pos[u] for u in nb[v]))
        A[bad] += 1
    return svo, A


def brute_st(n, edges, s, t):
    nb = adj(n, edges)
    cnt = 0
    for order in itertools.permutations(range(n)):
        if order[0] != s or order[-1] != t:
            continue
        pos = {v: i for i, v in enumerate(order)}
        if all(any(pos[u] < pos[v] for u in nb[v]) and any(pos[u] > pos[v] for u in nb[v])
               for v in range(n) if v not in (s, t)):
            cnt += 1
    return cnt


# ------------------------------------------------------------------ the instance

def svo_instance(n, edges, first=None, drop_bot=False, one_neighbour=False):
    """Variables: a_v = v, c_v = n + v, bot = 2n. Returns (nvars, comparisons, shadows, bot)."""
    nb = adj(n, edges)
    bot = 2 * n
    comps = [] if drop_bot else [(bot, v) for v in range(n)]
    for v in range(n):
        nbrs = sorted(nb[v])
        if one_neighbour:
            nbrs = nbrs[:1]
        comps += [(n + v, u) for u in nbrs]
    if first is not None:
        comps += [(first, w) for w in range(n) if w != first]
    shadows = [(n + v, v) for v in range(n)]
    return 2 * n + 1, comps, shadows, bot


def literal_surjection_sum(nvars, comps, shadows, bot, j, chunk=1 << 20):
    """Polynomial in w (list) of the sum over surjections onto {0..j-1} satisfying comps."""
    poly = [0] * (len(shadows) + 1)
    total = j ** nvars
    for start in range(0, total, chunk):
        idx = np.arange(start, min(total, start + chunk), dtype=np.int64)
        grid = np.empty((len(idx), nvars), dtype=np.int64)
        rest = idx.copy()
        for x in range(nvars):
            grid[:, x] = rest % j
            rest //= j
        ok = np.ones(len(idx), dtype=bool)
        for val in range(j):
            ok &= (grid == val).any(axis=1)
        for x, y in comps:
            ok &= grid[:, x] < grid[:, y]
        k = np.zeros(len(idx), dtype=np.int64)
        for c, a in shadows:
            is_bot = grid[:, c] == grid[:, bot]
            is_a = (grid[:, c] == grid[:, a]) & ~is_bot
            ok &= is_bot | is_a
            k += is_a
        hist = np.bincount(k[ok], minlength=len(poly))
        for d in range(len(poly)):
            poly[d] += int(hist[d])
    return poly


def eliminated_partition_function(n, comps, shadows, bot, q, top=None):
    """Z(I^(q)) as w-polynomial: all maps of a_v, bot (and top) to {0..q-1}; each shadow c is
    summed out exactly, since it occurs only in its own constraint and its own comparisons."""
    deg = len(shadows)
    if q == 0:
        return [0] * (deg + 1)
    core = list(range(n)) + [bot] + ([top] if top is not None else [])
    pos = {x: i for i, x in enumerate(core)}
    grid = np.array(list(itertools.product(range(q), repeat=len(core))), dtype=np.int64)
    shadow_vars = {item[0] for item in shadows}
    ok = np.ones(len(grid), dtype=bool)
    for x, y in comps:
        if x not in shadow_vars and y not in shadow_vars:
            ok &= grid[:, pos[x]] < grid[:, pos[y]]
    grid = grid[ok]
    cur = np.zeros((len(grid), 1), dtype=object)
    cur[:, 0] = 1
    for c, a, base in shadows_with_base(shadows, bot):
        lower = [y for x, y in comps if x == c]      # c < a_y
        upper = [x for x, y in comps if y == c]      # a_x < c
        n_base = np.zeros(len(grid), dtype=np.int64)
        n_a = np.zeros(len(grid), dtype=np.int64)
        for val in range(q):
            okc = np.ones(len(grid), dtype=bool)
            for y in lower:
                okc &= val < grid[:, pos[y]]
            for x in upper:
                okc &= grid[:, pos[x]] < val
            at_base = val == grid[:, pos[base]]
            at_a = (val == grid[:, pos[a]]) & ~at_base
            n_base += okc & at_base
            n_a += okc & at_a
        nxt = np.zeros((len(grid), cur.shape[1] + 1), dtype=object)
        nxt[:, :-1] += cur * n_base[:, None].astype(object)
        nxt[:, 1:] += cur * n_a[:, None].astype(object)
        cur = nxt
    tot = cur.sum(axis=0)
    out = [int(x) for x in tot]
    return out + [0] * (deg + 1 - len(out))


def shadows_with_base(shadows, bot):
    for item in shadows:
        if len(item) == 3:
            yield item
        else:
            c, a = item
            yield c, a, bot


def invert(zs, j):
    out = [0] * max(len(z) for z in zs)
    for i in range(j + 1):
        s = (-1) ** (j - i) * comb(j, i)
        for d, c in enumerate(zs[i]):
            out[d] += s * c
    return out


def w_to_y(p):
    out = [0] * len(p)
    for d, c in enumerate(p):
        for i in range(d + 1):
            out[i] += c * comb(d, i) * (-1) ** (d - i)
    return out


def expected_unrooted(A):
    """sum_k A_k y^(k+1) as a coefficient list of length n+1."""
    n = len(A) - 1
    out = [0] * (n + 1)
    for k in range(n):
        out[k + 1] += A[k]
    assert A[n] == 0
    return out


def canon(n, edges):
    best = None
    for perm in itertools.permutations(range(n)):
        e = tuple(sorted(tuple(sorted((perm[u], perm[v]))) for u, v in edges))
        best = e if best is None or e < best else best
    return best


def iso_classes(n):
    pairs = list(itertools.combinations(range(n), 2))
    seen = {}
    for mask in range(1 << len(pairs)):
        e = [p for i, p in enumerate(pairs) if mask >> i & 1]
        seen.setdefault(canon(n, e), e)
    return list(seen.values())


def line_graph(edges):
    m = len(edges)
    return m, [(i, k) for i, k in itertools.combinations(range(m), 2)
               if set(edges[i]) & set(edges[k])]


def via_inversion(n, edges, first=None):
    nv, comps, shadows, bot = svo_instance(n, edges, first)
    zs = [eliminated_partition_function(n, comps, shadows, bot, q) for q in range(n + 2)]
    return w_to_y(invert(zs, n + 1))


# ------------------------------------------------------------------ checks

def main():
    print("== (L) literal surjection sums, all graphs up to isomorphism, n <= 4 ==")
    for n in range(1, 5):
        bad = 0
        rows = []
        for edges in iso_classes(n):
            svo, A = brute(n, edges)
            assert svo == A[0]
            nv, comps, shadows, bot = svo_instance(n, edges)
            got = w_to_y(literal_surjection_sum(nv, comps, shadows, bot, n + 1))
            if got != expected_unrooted(A):
                bad += 1
            rows.append((len(edges), svo))
        print(f"n={n}: graphs={len(rows)}, mismatches={bad}, (edges, #SVO)={rows}")

    print("== (L) rooted form (comparisons a_f < a_w), all graphs up to iso, n <= 4, all f ==")
    bad = cnt = 0
    for n in range(1, 5):
        for edges in iso_classes(n):
            for f in range(n):
                svo, A = brute(n, edges, first=f)
                nv, comps, shadows, bot = svo_instance(n, edges, first=f)
                got = w_to_y(literal_surjection_sum(nv, comps, shadows, bot, n + 1))
                cnt += 1
                bad += got != expected_unrooted(A)
    print(f"instances={cnt}, mismatches={bad}")

    print("== (I) inversion through lem:surjections, random graphs n = 5, 6 ==")
    rng = random.Random(4242)
    for n, trials in ((5, 10), (6, 5)):
        bad = 0
        rows = []
        for _ in range(trials):
            p = rng.choice([0.25, 0.45, 0.7])
            edges = [e for e in itertools.combinations(range(n), 2) if rng.random() < p]
            svo, A = brute(n, edges)
            got = via_inversion(n, edges)
            bad += got != expected_unrooted(A)
            rows.append((len(edges), svo))
        print(f"n={n}: graphs={trials}, mismatches={bad}, (edges, #SVO)={rows}")

    print("== published values ==")
    c5chord = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 3)]
    got = via_inversion(5, c5chord)
    print(f"C5 plus chord (Agrawal-Erturk-Louis, Appendix A.1, sigma = 60): coefficient of y = {got[1]}")
    k4 = list(itertools.combinations(range(4), 2))
    m, lk4 = line_graph(k4)
    stanley = factorial(6) * factorial(4) // (2 * 15)
    print(f"shellings of K4 = SVOs of L(K4): encoding {via_inversion(m, lk4)[1]}, "
          f"Stanley's formula {stanley}")
    k23 = [(0, x) for x in (2, 3, 4)] + [(1, x) for x in (2, 3, 4)]
    m, lk23 = line_graph(k23)
    gaopeng = factorial(6) * 5 // comb(5, 2)
    print(f"shellings of K2,3 = SVOs of L(K2,3): encoding {via_inversion(m, lk23)[1]}, "
          f"Gao-Peng formula {gaopeng}")

    print("== st-numberings: shadows only for v not in {s,t}; literal n = 3, eliminated n = 4, 5 ==")

    def st_instance(n, edges, s, t):
        nb = adj(n, edges)
        mid = [v for v in range(n) if v not in (s, t)]
        bot, top = n, n + 1
        comps = [(bot, v) for v in range(n)] + [(v, top) for v in range(n)]
        comps += [(s, w) for w in range(n) if w != s] + [(w, t) for w in range(n) if w != t]
        shadows = []
        nxt = n + 2
        for v in mid:
            c, d = nxt, nxt + 1
            nxt += 2
            comps += [(c, u) for u in nb[v]] + [(u, d) for u in nb[v]]
            shadows += [(c, v, bot), (d, v, top)]
        return nxt, comps, shadows, bot, top

    def st_literal(n, edges, s, t):
        nv, comps, shadows, bot, top = st_instance(n, edges, s, t)
        j = n + 2
        total = 0
        for vals in itertools.product(range(j), repeat=nv):
            if len(set(vals)) != j or any(vals[x] >= vals[y] for x, y in comps):
                continue
            prod = 1
            for c, a, base in shadows:
                if vals[c] == vals[base]:
                    pass
                elif vals[c] == vals[a]:
                    prod = -prod
                else:
                    prod = 0
                    break
            total += prod
        return total

    def st_eliminated(n, edges, s, t):
        nv, comps, shadows, bot, top = st_instance(n, edges, s, t)
        j = n + 2
        zs = [eliminated_partition_function(n, comps, shadows, bot, q, top=top)
              for q in range(j + 1)]
        zw = invert(zs, j)
        return sum(c * (-1) ** d for d, c in enumerate(zw))   # w = -1

    bad = cnt = nz = 0
    for edges in iso_classes(3):
        for s, t in itertools.permutations(range(3), 2):
            b = brute_st(3, edges, s, t)
            cnt += 1
            nz += b > 0
            bad += st_literal(3, edges, s, t) != b
    print(f"n=3 literal: triples={cnt}, nonzero={nz}, mismatches={bad}")
    for n in (4, 5):
        bad = cnt = nz = 0
        cases = [(e, st) for e in iso_classes(4) for st in itertools.permutations(range(4), 2)] \
            if n == 4 else [([e for e in itertools.combinations(range(5), 2) if rng.random() < 0.6],
                             tuple(rng.sample(range(5), 2))) for _ in range(8)]
        for edges, (s, t) in cases:
            b = brute_st(n, edges, s, t)
            cnt += 1
            nz += b > 0
            bad += st_eliminated(n, edges, s, t) != b
        print(f"n={n} eliminated: triples={cnt}, nonzero={nz}, mismatches={bad}")

    print("== mutation tests (literal, all graphs up to iso, n = 3, 4); each should mismatch ==")
    for name in ("no comparisons bot < a_v", "j = n", "j = n + 2", "weight y instead of y - 1",
                 "shadow compared with one neighbour only"):
        bad = cnt = 0
        for n in (3, 4):
            for edges in iso_classes(n):
                _, A = brute(n, edges)
                nv, comps, shadows, bot = svo_instance(
                    n, edges, drop_bot=name.startswith("no comparisons"),
                    one_neighbour=name.startswith("shadow"))
                j = {"j = n": n, "j = n + 2": n + 2}.get(name, n + 1)
                pw = literal_surjection_sum(nv, comps, shadows, bot, j)
                got = pw if name.startswith("weight y") else w_to_y(pw)
                cnt += 1
                bad += got != expected_unrooted(A)
        print(f"mutation '{name}': {bad} of {cnt} graphs mismatch")


if __name__ == "__main__":
    main()
