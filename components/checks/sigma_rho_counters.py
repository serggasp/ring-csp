#!/usr/bin/env python3
# It tests cor:sigma-rho (the prefix-sum counters of its proof) in paper/main.tex.
# Letters used below: Theorem W = thm:tandon-width, Corollary K = cor:components-width,
# Corollary D = cor:sigma-rho, Corollary M = cor:class-counts; 'width constraints' are the
# wide constraints, 'further variables' the auxiliary variables, 'block counters' the prefix-sum counters.
"""Check of the prefix-sum counters in the proof of Corollary D (cor:sigma-rho).

Run with:  python3 -I sigma_rho_counters.py

For random simple graphs with n <= 7 vertices, random k (often larger than all degrees),
random sets sigma_v, rho_v subsets of {0,...,k+1} and random costs kappa_v, the script

  1. builds the instance of Section 6 exactly as written: a Boolean x_v per vertex, the vertex
     constraint (value j1*j3^kappa_v at x_v=1), the edge constraint (value j2 at x_u=x_v=1;
     optionally j4 at x_u != x_v, for the remark on edges leaving U), the degree-0 constraint, and
     for a vertex of degree d >= 1: k_v = min{k,d}, b_v = ceil(log(k_v+2)), t_v = ceil(d/b_v)
     blocks of at most b_v consecutive neighbours, counters z_{v,1..t_v} with domain
     {0,...,k_v+1}, block constraints [z_j = min{k_v+1, z_{j-1} + sum of the block}] with z_0 = 0,
     and the final constraint [z_t in sigma_v] at x_v=1, [z_t in rho_v] at x_v=0;
  2. computes the component polynomial P(y) = sum over all assignments of y^{k(G[U])} times the
     product of the constraint values, with j1, j2, j3, j4 kept as formal indeterminates (this is
     the same as interpolating in them), by brute force over the assignments; the sum over the
     counters is done vertex by vertex (the counters of different vertices lie in disjoint
     constraints), and for tiny instances also jointly over all variables, without factorising;
  3. compares the coefficient of y with a direct enumeration of the sets U of the statement of
     Corollary D, by (|U|, |E(G[U])|, kappa(U)) and also by edges leaving U;
  4. checks mu = 0 (for every assignment of the x_v, at most one assignment of the counters makes
     every width constraint nonzero, and exactly one makes every block constraint nonzero), and
     z_{v,t_v} = d_U(v) at that assignment;
  5. checks the width claims of Section 6: block width <= 2 log(k_v+2) + b_v <= 3 b_v, at most
     d/b_v + 1 blocks, block total <= 3d + 3b_v <= 6d + 3, last constraint <= d + 2,
     total width <= 3n + 2m + sum_v (7 d(v) + 5) = 8n + 16m, largest width <= 3 ceil(log(n+1)),
     also on larger random graphs (widths only);
  6. runs mutations that must fail.
"""

import itertools
import math
import random
import sys
import time
from collections import defaultdict

EPS = 1e-9


def clog2(x):
    """ceil(log2 x) for an integer x >= 1, exactly."""
    return (x - 1).bit_length()


def random_graph(n, rng):
    p = rng.choice([0.2, 0.35, 0.5, 0.7, 0.9])
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
    nbrs = [[] for _ in range(n)]
    for u, v in edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    for v in range(n):
        rng.shuffle(nbrs[v])  # "in a fixed order": any fixed order
    return edges, nbrs


def components(n, nbrs, U):
    seen = set()
    k = 0
    for s in U:
        if s in seen:
            continue
        k += 1
        stack = [s]
        seen.add(s)
        while stack:
            a = stack.pop()
            for b in nbrs[a]:
                if b in U and b not in seen:
                    seen.add(b)
                    stack.append(b)
    return k


# ---------------------------------------------------------------------------------------------
# The construction of Section 6, with optional mutations.
# ---------------------------------------------------------------------------------------------

def build(n, nbrs, k, sigma, rho, mutation=None):
    """Return, for every vertex v of degree >= 1, its counter data:
    (kv, bv, blocks, cap, dom) where blocks is the list of neighbour blocks, cap the cap of the
    counter (k_v + 1 in the note) and dom the counter domain {0,...,dom-1}."""
    data = {}
    for v in range(n):
        d = len(nbrs[v])
        if d == 0:
            continue
        kv = min(k, d)
        if mutation == "kv_d_minus_2":
            kv = max(0, min(k, d - 2))
        if mutation == "no_kv":  # use k itself: correct values, but widths depend on k
            kv = k
        bv = clog2(kv + 2)
        tv = -(-d // bv)
        blocks = [nbrs[v][j * bv:(j + 1) * bv] for j in range(tv)]
        cap = kv + 1
        if mutation == "cap_kv":
            cap = kv
        dom = kv + 2
        data[v] = (kv, bv, blocks, cap, dom)
    return data


def block_ok(zprev, znew, xs, cap, mutation=None):
    s = sum(xs)
    if mutation == "drop_last_in_block" and len(xs) >= 2:
        s = sum(xs[:-1])
    return znew == min(cap, zprev + s)


def vertex_counter_sum(v, x, nbrs, data, sigma, rho, mutation=None, stats=None):
    """Brute-force sum over the counters of v of the product of its block constraints and its
    final constraint, at the assignment x of the vertex variables. Values are 0/1."""
    kv, bv, blocks, cap, dom = data[v]
    tv = len(blocks)
    z0 = 1 if mutation == "z0_one" else 0
    total = 0
    n_blocks_ok = 0
    n_all_ok = 0
    zfinal_ok = None
    for zs in itertools.product(range(dom), repeat=tv):
        ok = True
        prev = z0
        for j in range(tv):
            if not block_ok(prev, zs[j], [x[u] for u in blocks[j]], cap, mutation):
                ok = False
                break
            prev = zs[j]
        if not ok:
            continue
        n_blocks_ok += 1
        zt = zs[-1]
        fin = (zt in sigma[v]) if x[v] == 1 else (zt in rho[v])
        if fin:
            n_all_ok += 1
            total += 1
            zfinal_ok = zt
        if stats is not None:
            stats["zt_values"].append(zt)
    if stats is not None:
        stats["n_blocks_ok"] = n_blocks_ok
        stats["n_all_ok"] = n_all_ok
    return total


def component_polynomial(n, edges, nbrs, k, sigma, rho, kappa, data, with_boundary, mutation=None,
                         check_mu=False, failures=None):
    """P(y) as a dict (kU, a, b, c, e) -> integer coefficient, for the formal weight
    j1^a j2^b j3^c j4^e. Counters summed vertex by vertex, with a cache on the local view."""
    P = defaultdict(int)
    cache = {}
    for xbits in range(1 << n):
        x = [(xbits >> v) & 1 for v in range(n)]
        U = {v for v in range(n) if x[v]}
        prod = 1
        # degree-0 constraint
        for v in range(n):
            if not nbrs[v]:
                if mutation == "drop_deg0":
                    continue
                ok = (0 in sigma[v]) if x[v] else (0 in rho[v])
                if not ok:
                    prod = 0
                    break
        if prod == 0:
            continue
        for v in data:
            key = (v, x[v]) + tuple(x[u] for u in nbrs[v])
            if check_mu:
                stats = {"zt_values": []}
                val = vertex_counter_sum(v, x, nbrs, data, sigma, rho, mutation, stats)
                # mu = 0: exactly one counter assignment satisfies the block constraints
                if stats["n_blocks_ok"] != 1 or stats["n_all_ok"] > 1:
                    failures.append(("mu", v, xbits, stats["n_blocks_ok"], stats["n_all_ok"]))
                # z_{v,t_v} = d_U(v) at it
                cnt = sum(x[u] for u in nbrs[v])
                dU = min(cnt, k + 1)
                if stats["zt_values"] and stats["zt_values"][0] != dU:
                    # d_U(v) uses k+1 as the cap; z uses k_v+1; equal by the note's argument
                    failures.append(("z=d_U", v, xbits, stats["zt_values"][0], dU))
            else:
                if key not in cache:
                    cache[key] = vertex_counter_sum(v, x, nbrs, data, sigma, rho, mutation)
                val = cache[key]
            if val == 0:
                prod = 0
                break
            prod *= val
        if prod == 0:
            continue
        a = len(U)
        c = sum(kappa[v] for v in U)
        b = sum(1 for (u, w) in edges if x[u] and x[w])
        e = sum(1 for (u, w) in edges if x[u] != x[w]) if with_boundary else 0
        kU = components(n, nbrs, U)
        P[(kU, a, b, c, e)] += prod
    return P


def joint_brute_force(n, edges, nbrs, k, sigma, rho, kappa, data, with_boundary):
    """Same polynomial, by enumerating all joint assignments of x and of every counter."""
    P = defaultdict(int)
    zvars = []
    for v in data:
        kv, bv, blocks, cap, dom = data[v]
        for j in range(len(blocks)):
            zvars.append((v, j, dom))
    doms = [range(2)] * n + [range(dom) for (_, _, dom) in zvars]
    for assignment in itertools.product(*doms):
        x = assignment[:n]
        z = {}
        for idx, (v, j, dom) in enumerate(zvars):
            z[(v, j)] = assignment[n + idx]
        ok = True
        for v in range(n):
            if not nbrs[v]:
                if not ((0 in sigma[v]) if x[v] else (0 in rho[v])):
                    ok = False
                    break
        if not ok:
            continue
        for v in data:
            kv, bv, blocks, cap, dom = data[v]
            prev = 0
            for j, blk in enumerate(blocks):
                if not block_ok(prev, z[(v, j)], [x[u] for u in blk], cap):
                    ok = False
                    break
                prev = z[(v, j)]
            if not ok:
                break
            zt = z[(v, len(blocks) - 1)]
            if not ((zt in sigma[v]) if x[v] else (zt in rho[v])):
                ok = False
                break
        if not ok:
            continue
        U = {v for v in range(n) if x[v]}
        a = len(U)
        c = sum(kappa[v] for v in U)
        b = sum(1 for (u, w) in edges if x[u] and x[w])
        e = sum(1 for (u, w) in edges if x[u] != x[w]) if with_boundary else 0
        P[(components(n, nbrs, U), a, b, c, e)] += 1
    return P


def direct_counts(n, edges, nbrs, k, sigma, rho, kappa, with_boundary):
    """Numbers of the statement of Corollary D, by (s, i, h, e) with s >= 1."""
    C = defaultdict(int)
    for xbits in range(1, 1 << n):
        U = {v for v in range(n) if (xbits >> v) & 1}
        if components(n, nbrs, U) != 1:
            continue
        good = True
        for v in range(n):
            dU = min(sum(1 for u in nbrs[v] if u in U), k + 1)
            if v in U and dU not in sigma[v]:
                good = False
                break
            if v not in U and dU not in rho[v]:
                good = False
                break
        if not good:
            continue
        s = len(U)
        i = sum(1 for (u, w) in edges if u in U and w in U)
        h = sum(kappa[v] for v in U)
        e = sum(1 for (u, w) in edges if (u in U) != (w in U)) if with_boundary else 0
        C[(s, i, h, e)] += 1
    return C


def coeff_y(P):
    out = defaultdict(int)
    for (kU, a, b, c, e), val in P.items():
        if kU == 1 and val:
            out[(a, b, c, e)] += val
    return {key: val for key, val in out.items() if val}


# ---------------------------------------------------------------------------------------------
# Width claims of Section 6.
# ---------------------------------------------------------------------------------------------

def width_check(n, edges, nbrs, data):
    """Return a list of violated width claims (empty if all hold)."""
    bad = []
    m = len(edges)
    total = 0.0
    largest = 0.0
    total += n * 1.0          # vertex constraints, scope {x_v}
    total += 2.0 * m          # edge constraints, scope {x_u, x_v}
    largest = max(largest, 1.0 if n else 0.0, 2.0 if m else 0.0)
    for v in range(n):
        d = len(nbrs[v])
        if d == 0:
            total += 1.0      # degree-0 constraint, scope {x_v}
            largest = max(largest, 1.0)
            continue
        kv, bv, blocks, cap, dom = data[v]
        wz = math.log2(dom)
        block_total = 0.0
        for j, blk in enumerate(blocks):
            w = (wz if j >= 1 else 0.0) + wz + len(blk)
            if w > 2 * math.log2(kv + 2) + bv + EPS:
                bad.append(("block > 2log(kv+2)+bv", v, w))
            if w > 3 * bv + EPS:
                bad.append(("block > 3bv", v, w))
            block_total += w
            largest = max(largest, w)
        if len(blocks) > d / bv + 1 + EPS:
            bad.append(("blocks > d/bv+1", v))
        if block_total > 3 * d + 3 * bv + EPS:
            bad.append(("block total > 3d+3bv", v))
        if block_total > 6 * d + 3 + EPS:
            bad.append(("block total > 6d+3", v))
        if bv > clog2(d + 2) or clog2(d + 2) > d + 1:
            bad.append(("bv <= ceil(log(d+2)) <= d+1", v))
        wlast = 1.0 + wz
        if wlast > d + 2 + EPS:
            bad.append(("last > d+2", v))
        largest = max(largest, wlast)
        total += block_total + wlast
    bound = 3 * n + 2 * m + sum(7 * len(nbrs[v]) + 5 for v in range(n))
    if bound != 8 * n + 16 * m:
        bad.append(("3n+2m+sum(7d+5) != 8n+16m", bound))
    if total > 8 * n + 16 * m + EPS:
        bad.append(("total > 8n+16m", total))
    if n >= 1 and largest > 3 * clog2(n + 1) + EPS:
        bad.append(("largest > 3ceil(log(n+1))", largest, n))
    return bad, total, largest


# ---------------------------------------------------------------------------------------------

def random_instance(rng, nmax=7):
    n = rng.randint(1, nmax)
    edges, nbrs = random_graph(n, rng)
    maxdeg = max((len(a) for a in nbrs), default=0)
    r = rng.random()
    if r < 0.4:
        k = rng.randint(maxdeg + 1, maxdeg + 6)  # k larger than every degree
    elif r < 0.55:
        k = 0
    else:
        k = rng.randint(0, max(1, maxdeg))
    universe = list(range(k + 2))
    sigma, rho = [], []
    for v in range(n):
        mode = rng.random()
        if mode < 0.15:
            sv = set(universe)
        else:
            sv = {a for a in universe if rng.random() < 0.5}
        mode = rng.random()
        if mode < 0.4:
            rv = set(universe)
        else:
            rv = {a for a in universe if rng.random() < 0.6}
        sigma.append(sv)
        rho.append(rv)
    C = rng.choice([0, 1])
    kappa = [rng.randint(0, max(0, n ** C if C else 0)) for _ in range(n)]
    return n, edges, nbrs, k, sigma, rho, kappa


def named_examples():
    """A few structured instances: cycles, paths, cliques, stars with the examples of the note."""
    out = []
    def mk(n, edges):
        nbrs = [[] for _ in range(n)]
        for u, v in edges:
            nbrs[u].append(v)
            nbrs[v].append(u)
        return edges, nbrs
    # C_6 plus a chord, induced cycles with sigma={2}, k=2
    e, nb = mk(6, [(i, (i + 1) % 6) for i in range(6)] + [(0, 3)])
    out.append((6, e, nb, 2, [{2}] * 6, [set(range(4))] * 6, [1] * 6))
    # K_5: connected induced 3-regular (sigma={3}, k=3) -> K_4's
    e, nb = mk(5, [(u, v) for u in range(5) for v in range(u + 1, 5)])
    out.append((5, e, nb, 3, [{3}] * 5, [set(range(5))] * 5, [0, 1, 2, 3, 4]))
    # star K_{1,5}, perfect domination rho={1}, k=1; and k much larger than degrees
    e, nb = mk(6, [(0, i) for i in range(1, 6)])
    out.append((6, e, nb, 1, [set(range(3))] * 6, [{1}] * 6, [0] * 6))
    out.append((6, e, nb, 9, [set(range(11))] * 6, [{9, 10}] * 6, [0] * 6))
    # path P_7 with sigma={1,2}, k=2 (induced paths) and an isolated-free check
    e, nb = mk(7, [(i, i + 1) for i in range(6)])
    out.append((7, e, nb, 2, [{1, 2}] * 7, [set(range(4))] * 7, [1] * 7))
    # graph with isolated vertices: degree-0 constraints
    e, nb = mk(5, [(0, 1), (1, 2)])
    out.append((5, e, nb, 4, [{0, 1}] * 5, [{0}] * 5, [0] * 5))
    return out


def main():
    t0 = time.time()
    rng = random.Random(20261225)
    n_inst = 0
    n_joint = 0
    n_large_k = 0
    fails = []

    instances = named_examples()
    for _ in range(5000):
        instances.append(random_instance(rng))

    for idx, (n, edges, nbrs, k, sigma, rho, kappa) in enumerate(instances):
        with_boundary = (idx % 2 == 1)
        data = build(n, nbrs, k, sigma, rho)
        maxdeg = max((len(a) for a in nbrs), default=0)
        if k > maxdeg:
            n_large_k += 1
        check_mu = (idx % 5 == 0)
        mu_fail = []
        P = component_polynomial(n, edges, nbrs, k, sigma, rho, kappa, data, with_boundary,
                                 check_mu=check_mu, failures=mu_fail)
        got = coeff_y(P)
        want = {key: val for key, val in direct_counts(n, edges, nbrs, k, sigma, rho, kappa,
                                                       with_boundary).items() if val}
        if got != want:
            fails.append(("count", idx, n, k))
        if mu_fail:
            fails.append(("mu/z", idx, mu_fail[:3]))
        bad, _, _ = width_check(n, edges, nbrs, data)
        if bad:
            fails.append(("width", idx, bad[:3]))
        # joint brute force on tiny instances
        size = 2 ** n
        for v in data:
            size *= data[v][4] ** len(data[v][2])
        if size <= 60000:
            PJ = joint_brute_force(n, edges, nbrs, k, sigma, rho, kappa, data, with_boundary)
            if {kk: vv for kk, vv in PJ.items() if vv} != {kk: vv for kk, vv in P.items() if vv}:
                fails.append(("joint", idx, n, k))
            n_joint += 1
        n_inst += 1

    print(f"[main] instances: {n_inst} (k > max degree in {n_large_k}), "
          f"joint brute force on {n_joint}, failures: {len(fails)}")
    for f in fails[:10]:
        print("   FAIL", f)

    # widths only, on larger random graphs, including k = n^2 (much larger than every degree)
    wfails = []
    worst_total_ratio = 0.0
    worst_largest_ratio = 0.0
    n_w = 0
    for _ in range(3000):
        n = rng.randint(1, 120)
        edges, nbrs = random_graph(n, rng)
        k = rng.choice([0, 1, 2, 3, rng.randint(0, n), n * n, 10 ** 6])
        data = build(n, nbrs, k, None, None)
        bad, total, largest = width_check(n, edges, nbrs, data)
        if bad:
            wfails.append(bad[:2])
        m = len(edges)
        worst_total_ratio = max(worst_total_ratio, total / (8 * n + 16 * m))
        worst_largest_ratio = max(worst_largest_ratio, largest / (3 * clog2(n + 1)))
        n_w += 1
    print(f"[widths] graphs: {n_w}, n <= 120, k up to 10^6; failures: {len(wfails)}; "
          f"max total/(8n+16m) = {worst_total_ratio:.3f}; "
          f"max largest/(3ceil(log(n+1))) = {worst_largest_ratio:.3f}")
    for f in wfails[:5]:
        print("   FAIL", f)

    # mutations that must fail
    mutation_results = {}
    mrng = random.Random(7)
    mut_instances = named_examples() + [random_instance(mrng) for _ in range(400)]
    for mutation in ["cap_kv", "z0_one", "drop_last_in_block", "kv_d_minus_2", "drop_deg0"]:
        detected = 0
        for idx, (n, edges, nbrs, k, sigma, rho, kappa) in enumerate(mut_instances):
            data = build(n, nbrs, k, sigma, rho, mutation=mutation)
            P = component_polynomial(n, edges, nbrs, k, sigma, rho, kappa, data, False,
                                     mutation=mutation)
            got = coeff_y(P)
            want = {key: val for key, val in direct_counts(n, edges, nbrs, k, sigma, rho, kappa,
                                                           False).items() if val}
            if got != want:
                detected += 1
        mutation_results[mutation] = detected
    # width mutation: k in place of k_v; values stay correct, the width claim must fail
    detected_w = 0
    detected_val = 0
    for _ in range(200):
        n = mrng.randint(2, 30)
        edges, nbrs = random_graph(n, mrng)
        k = n * n
        data = build(n, nbrs, k, None, None, mutation="no_kv")
        bad, _, _ = width_check(n, edges, nbrs, data)
        if any(b[0].startswith("largest") or b[0].startswith("total") for b in bad):
            detected_w += 1
    mutation_results["no_kv (width claim)"] = detected_w
    for (n, edges, nbrs, k, sigma, rho, kappa) in mut_instances[:150]:
        data = build(n, nbrs, k, sigma, rho, mutation="no_kv")
        P = component_polynomial(n, edges, nbrs, k, sigma, rho, kappa, data, False,
                                 mutation="no_kv")
        if coeff_y(P) != {kk: vv for kk, vv in direct_counts(n, edges, nbrs, k, sigma, rho, kappa,
                                                               False).items() if vv}:
            detected_val += 1
    print("[mutations] instances on which each mutation is detected (must be > 0, "
          "except the values of no_kv, which must be 0):")
    for kname, val in mutation_results.items():
        print(f"   {kname}: {val}")
    print(f"   no_kv (values, expected 0): {detected_val}")

    ok = (not fails and not wfails and all(v > 0 for v in mutation_results.values())
          and detected_val == 0)
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
