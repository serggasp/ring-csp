"""Check F3b: enc:assembly-fixed (assembly accepts exactly the spanning trees).

Copy graphs Gamma of tiny normal forms (2 or 3 tasks, 1 to 3 items, at most
10 vertices: anchors, one port per item end, copy paths, item edges, a dummy
path), random vertex identifiers and item weights. For B_e in {2,3,4,6,8},
ell_0 in {1,2}, every edge set T containing the copy edges, and every
candidate X from a pool (the exterior data of every spanning tree of Gamma,
and mutants of them that pass (E1) and (E2)), we count the assembly data
(a_v, S_v, ptr_v) satisfying (A1)-(A4) of enc:assembly-fixed (main.tex; unit masses), with the
domains of the local values of the local system of the fixed graph: |S_v| >= 2
if a_v = 1, and ptr_v = none or (p, k) with p != v, 1 <= k <= floor(log2 B_e),
distance < 2^{k+1} and |out_v| < 2^k. R_v is the set of senders of the
assembly links that v receives, and a link exists only for 1 <= k <=
floor(log2 B_e) between two distinct vertices. The count
must be 1 if T is a spanning tree whose exterior data agree with X (pieces,
hosts, masses, flags, cut edges) and 0 otherwise.

The count is exhaustive. The search prunes only values that violate a
condition whatever the other values are: (A3) at v needs T[S_v] a tree with
least centroid v; and if v is active, every element F of Fr(S_v) other
than {v} is out_w for some w pointing to v, so w is in F, and either
|F| >= 2, a_w = 1, S_w = F and w = c(F) by (A3) at w, or F = {w} and
a_w = 0. Pointers are then enumerated among the targets p with a_p = 1 and
out_w in Fr(S_p) (necessary by (A2), (A3)), and all of (A1)-(A4) are
checked on every complete assignment.

Inactive vertices carry full local values: S_v ranges over all connected
sets of at most B_e vertices containing v also when a_v = 0, and (A2)
forces S_v = {v} there.

Mutation (I): (A2) without S_v = {v}; the count must exceed 1 (this is
an error found in review, which the earlier version of this check, modelling an
inactive vertex as (0, None), could not see).

Mutation (M): (A3) without the exact frontier (received sets with {v}
partition S_v, senders of sets of size >= 2 are their least centroids):
the count must exceed 1 somewhere.

Mutations of the domains (round-3 review): (S1) drop |S_v| >= 2 if a_v = 1,
so a vertex may be active with S_v = {v}; the count must exceed 1. (Pv) drop
p != v, and (Pk) drop k <= floor(log2 B_e): a pointer (v, k), respectively
(p, floor(log2 B_e)+1), carries no link, so its vertex lies in no R_p, and
(A1) still holds. To give (Pv) and (Pk) something to find, the candidates X also include, for every edge
set T with two components O and V - O, V - O a tree, the exterior data of
T restricted to V - O (expected count 0); each mutation must accept one.
Run: python3 -I f3_b_assembly.py
"""
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f3_common as C  # noqa: E402

D = 3


def copy_graph(rng):
    t = rng.choice([2, 3])
    nitems = rng.randint(1, 3 if t == 3 else 3)
    while t + 2 * nitems > 10:
        nitems -= 1
    items = [tuple(rng.sample(range(t), 2)) for _ in range(nitems)]
    verts = []  # labels
    anchor = {}
    ports = {v: [] for v in range(t)}
    for v in range(t):
        anchor[v] = len(verts)
        verts.append(("anchor", v))
    for i, (x, y) in enumerate(items):
        for z in (x, y):
            ports[z].append(len(verts))
            verts.append(("port", i, z))
    n = len(verts)
    perm = list(range(n))
    rng.shuffle(perm)
    edges, copy = [], set()
    eid = [0]

    def add(a, b, w, is_copy=False):
        edges.append((eid[0], perm[a], perm[b], w))
        if is_copy:
            copy.add(eid[0])
        eid[0] += 1

    for v in range(t):
        path = [anchor[v]] + ports[v]
        for a, b in zip(path, path[1:]):
            add(a, b, D + 1, True)
    for i, (x, y) in enumerate(items):
        px = [p for p in ports[x] if verts[p][1] == i][0]
        py = [p for p in ports[y] if verts[p][1] == i][0]
        add(px, py, rng.randint(1, D))
    for v in range(t - 1):
        add(anchor[v], anchor[v + 1], 0)
    return n, edges, copy


def mutants(core, n, adj, Be, rng):
    hosts, cuts = core
    out = []
    # flip the flag of a singleton host
    for i, (h, m, f) in enumerate(hosts):
        if m == 1:
            nh = list(hosts)
            nh[i] = (h, m, "small" if f == "exposed" else "exposed")
            out.append((tuple(sorted(nh)), cuts))
    # move the host of a piece to another vertex of the graph
    for i, (h, m, f) in enumerate(hosts):
        for h2 in range(n):
            if h2 == h or any(h2 == hh for hh, _, _ in hosts):
                continue
            nh = list(hosts)
            nh[i] = (h2, m, f)
            nc = tuple(sorted((e, p, ab, tuple(h2 if x == h else x for x in hh)) for e, p, ab, hh in cuts))
            out.append((tuple(sorted(nh)), nc))
    rng.shuffle(out)
    return out[:6]


def connected_sets(n, adj, v, Be):
    """All vertex sets S containing v, connected in adj, with |S| <= Be."""
    seen = {frozenset([v])}
    frontier_sets = [frozenset([v])]
    while frontier_sets:
        nxt = []
        for S in frontier_sets:
            if len(S) >= Be:
                continue
            for x in S:
                for y, _ in adj[x]:
                    if y not in S:
                        S2 = S | {y}
                        if S2 not in seen:
                            seen.add(S2)
                            nxt.append(S2)
        frontier_sets = nxt
    return sorted(seen, key=lambda S: (len(S), sorted(S)))


def count_assembly(n, edges, T, core, Be, ell0, dist, mutate=False, inactive_free=False, dom=None):
    """Count full assembly data (a_v, S_v, ptr_v) passing (A1)-(A4).

    S_v ranges, as in the local value of sec:own-encoding (main.tex), over all sets of at
    most Be vertices containing v and connected in Gamma, for active and
    inactive v alike. (A2) makes S_v = {v} when a_v = 0; with
    inactive_free=True this requirement is dropped (mutation for an error found in
    review), so S_v of an inactive vertex is free. The stored records of
    an inactive vertex are forced to rec_v by (C5) and are not modelled
    separately (they would only multiply the overcount of the mutation).
    """
    adjT = C.adj_of(n, edges, T)
    adjG = C.adj_of(n, edges, {e[0] for e in edges})
    inactive_sets = {v: (connected_sets(n, adjG, v, Be) if inactive_free else [frozenset([v])])
                     for v in range(n)}
    hosts, cuts = core
    hinfo = {h: (m, f) for h, m, f in hosts}
    kmax = int(math.floor(math.log2(Be)))
    # local candidates for S_v
    candS = {v: [] for v in range(n)}
    # domain: |S_v| >= 2 if a_v = 1; mutation S1 drops it
    for size in range(1 if dom == "S1" else 2, Be + 1):
        for S in itertools.combinations(range(n), size):
            S = frozenset(S)
            if not C.is_tree_on(S, adjT):
                continue
            c = C.least_centroid(S, adjT, {x: 1 for x in range(n)})
            candS[c].append(S)
    Tprio = {e[0]: C.prio(e) for e in edges}

    def a4_ok(v, out):
        # (A4) of the text says out_v = {v} if v is exposed; with unit masses
        # and |out| = m this is the test "exposed implies m = 1" below
        m, f = hinfo[v]
        if len(out) != m or (f == "exposed" and m != 1):
            return False
        if not C.is_tree_on(out, adjT) and len(out) > 1:
            return False
        leaving = set()
        for x in out:
            for y, e in adjT[x]:
                if y not in out:
                    leaving.add(e[0])
        listed = set()
        for (eid, p, (a, b), (ha, hb)) in cuts:
            if ha == v:
                if not (a in out and b not in out):
                    return False
            if hb == v:
                if not (b in out and a not in out):
                    return False
            if v in (ha, hb):
                if eid not in T or Tprio[eid] != p:
                    return False
                listed.add(eid)
        return leaving == listed

    domain = {}
    for v in range(n):
        vals = []
        if v in hinfo:
            # (A1): a_v = 0 if v is exposed or of mass 1; otherwise a_v is
            # free, and (A4) decides (with unit masses, a host of mass >= 2
            # cannot be inactive, as out_v = {v} has mass 1)
            m, f = hinfo[v]
            inact = [(0, S) for S in inactive_sets[v]] if a4_ok(v, frozenset([v])) else []
            if f == "exposed" or m == 1:
                vals = inact
            else:
                vals = [(1, S) for S in candS[v] if a4_ok(v, S)] + inact
        else:
            vals = [(0, S) for S in inactive_sets[v]] + [(1, S) for S in candS[v]]
        domain[v] = vals
    order = sorted(range(n), key=lambda v: (v not in hinfo, len(domain[v])))
    fr_cache = {}

    def frontier(S):
        if S not in fr_cache:
            fr_cache[S] = C.frontier(S, adjT, ell0)
        return fr_cache[S]

    total = 0
    assign = {}

    def norm(val):
        # requirements fix a_w and, if a_w = 1, S_w; S_w of an inactive w is
        # constrained by (A2) through its domain only
        return val if val[0] == 1 else (0, None)

    def requirements(v, val):
        a, S = val
        reqs = []
        if a == 1 and not mutate:
            for F in frontier(S):
                if F == frozenset([v]):
                    continue
                if len(F) >= 2:
                    w = C.least_centroid(F, adjT, {x: 1 for x in range(n)})
                    reqs.append((w, (1, F)))
                elif dom != "S1":
                    reqs.append((next(iter(F)), (0, None)))
        return reqs

    def pointers_count():
        out = {v: (assign[v][1] if assign[v][0] == 1 else frozenset([v])) for v in range(n)}
        cands = {}
        for w in range(n):
            if w in hinfo:
                cands[w] = [None]
                continue
            lst = []
            for p in range(n):
                if p == w or assign[p][0] != 1:
                    continue
                Sp = assign[p][1]
                k = int(math.floor(math.log2(len(Sp))))
                if not (1 <= k <= kmax and dist[w][p] < 2 ** (k + 1) and len(out[w]) < 2 ** k):
                    continue
                if mutate:
                    if not (out[w] < Sp and p not in out[w]):
                        continue
                elif out[w] not in frontier(Sp):
                    continue
                lst.append((p, k))
            # pointers outside the domain, which carry no link: (w, k) under
            # mutation Pv, (p, kmax + 1) under mutation Pk
            if dom == "Pv":
                lst += [(w, k) for k in range(1, kmax + 1) if len(out[w]) < 2 ** k]
            if dom == "Pk" and len(out[w]) < 2 ** (kmax + 1):
                lst += [(p, kmax + 1) for p in range(n) if p != w and dist[w][p] < 2 ** (kmax + 2)]
            if not lst:
                return 0
            cands[w] = lst
        cnt = 0
        ws = list(range(n))
        for choice in itertools.product(*[cands[w] for w in ws]):
            ptr = dict(zip(ws, choice))
            # R_v: senders of links received by v; a link needs p != w and k <= kmax
            R = {v: [w for w in ws if ptr[w] is not None and ptr[w][0] == v
                     and v != w and ptr[w][1] <= kmax] for v in range(n)}
            ok = True
            for v in range(n):
                if assign[v][0] == 0:
                    if R[v]:
                        ok = False
                        break
                    continue
                Sv = assign[v][1]
                sets = [out[w] for w in R[v]]
                if any(v in X for X in sets):
                    ok = False
                    break
                if sum(len(X) for X in sets) != len(frozenset().union(*sets)) if sets else False:
                    ok = False
                    break
                if frozenset([v]).union(*sets) != Sv:
                    ok = False
                    break
                if mutate:
                    for w in R[v]:
                        if len(out[w]) >= 2 and C.least_centroid(out[w], adjT, {x: 1 for x in range(n)}) != w:
                            ok = False
                else:
                    if sorted(map(sorted, frontier(Sv))) != sorted(map(sorted, [frozenset([v])] + sets)):
                        ok = False
                        break
                for w in R[v]:
                    k = ptr[w][1]
                    if not (2 ** k <= len(Sv) < 2 ** (k + 1)):
                        ok = False
                if not ok:
                    break
            cnt += ok
        return cnt

    def rec(i, req):
        nonlocal total
        if i == len(order):
            total += pointers_count()
            return
        v = order[i]
        for val in domain[v]:
            if v in req and req[v] != norm(val):
                continue
            ok = True
            newreq = dict(req)
            for w, r in requirements(v, val):
                if w in newreq and newreq[w] != r:
                    ok = False
                    break
                if w in assign:
                    if norm(assign[w]) != r:
                        ok = False
                        break
                newreq[w] = r
            if not ok:
                continue
            assign[v] = val
            rec(i + 1, newreq)
            del assign[v]

    rec(0, {})
    return total


def exposure_on(V, adj, Be):
    """Unit-mass exposure of the tree adj on the vertex set V."""
    mass = {x: 1 for x in V}
    pieces = []

    def rec(S):
        c = C.least_centroid(S, adj, mass)
        if len(S) <= Be:
            pieces.append((c, frozenset(S), "small"))
            return
        pieces.append((c, frozenset([c]), "exposed"))
        for K in C.components(set(S) - {c}, adj):
            rec(K)

    rec(set(V))
    return pieces


def detached_cores(n, adjT, Be):
    """For an edge set T with two components O and V - O, V - O a tree: the
    exterior data of T on V - O (orphan candidates, expected count 0)."""
    out = []
    comps = C.components(range(n), adjT)
    if len(comps) != 2:
        return out
    for O in comps:
        V = [x for x in range(n) if x not in O]
        adjR = {x: [(y, e) for y, e in adjT[x] if y not in O] for x in V}
        if not C.is_tree_on(set(V), adjR):
            continue
        core = C.core_of(exposure_on(V, adjR, Be), adjR, {x: 1 for x in V})
        if C.check_E1(core) and C.check_E2(core, Be):
            out.append(core)
    return out


def run(ngraphs, seed, mutate=False, stop_on_detect=False, inactive_free=False, dom=None,
        detached=True):
    rng = random.Random(seed)
    stats = {"cases": 0, "trees": 0, "fail": 0, "multi": 0}
    for g in range(ngraphs):
        n, edges, copy = copy_graph(rng)
        dist = C.dist_matrix(n, edges)
        adjG = C.adj_of(n, edges, {e[0] for e in edges})
        sts = C.spanning_trees(n, edges, copy)
        noncopy = [e[0] for e in edges if e[0] not in copy]
        for Be in (2, 3, 4, 6, 8):
            pool = []
            for T2 in sts:
                adj2 = C.adj_of(n, edges, T2)
                core = C.core_of(C.exposure(n, adj2, {x: 1 for x in range(n)}, Be), adj2, {x: 1 for x in range(n)})
                if core not in pool:
                    pool.append(core)
            extra = []
            for core in list(pool):
                for mc in mutants(core, n, adjG, Be, rng):
                    if C.check_E1(mc) and C.check_E2(mc, Be) and mc not in pool and mc not in extra:
                        extra.append(mc)
            pool += extra[:8]
            for ell0 in (1, 2):
                for mask in range(1 << len(noncopy)):
                    T = frozenset(copy | {noncopy[i] for i in range(len(noncopy)) if (mask >> i) & 1})
                    adjT = C.adj_of(n, edges, T)
                    is_st = len(T) == n - 1 and len(C.components(range(n), adjT)) == 1
                    tcore = None
                    if is_st:
                        tcore = C.core_of(C.exposure(n, adjT, {x: 1 for x in range(n)}, Be), adjT, {x: 1 for x in range(n)})
                    extra_cores = [] if (is_st or not detached) else \
                        [c for c in detached_cores(n, adjT, Be) if c not in pool]
                    for core in pool + extra_cores:
                        cnt = count_assembly(n, edges, T, core, Be, ell0, dist, mutate=mutate,
                                             inactive_free=inactive_free, dom=dom)
                        exp = 1 if (is_st and core == tcore) else 0
                        stats["cases"] += 1
                        stats["trees"] += exp
                        if cnt != exp:
                            stats["fail"] += 1
                            stats["multi"] += cnt > 1
                            if stop_on_detect:
                                return stats
    return stats


if __name__ == "__main__":
    s = run(40, 7)
    print("F3b assembly:", s)
    assert s["fail"] == 0, "F3b FAILED"
    sm = run(12, 7, mutate=True, stop_on_detect=True, detached=False)
    print("  mutation M (no exact frontier):", sm)
    assert sm["fail"] > 0, "mutation not detected"
    si = run(6, 7, inactive_free=True, stop_on_detect=True, detached=False)
    print("  mutation I (S_v free when a_v = 0, an error found in review):", si)
    assert si["fail"] > 0 and si["multi"] > 0, "mutation I not detected"
    s1 = run(6, 7, dom="S1", stop_on_detect=True, detached=False)
    print("  mutation S1 (|S_v| >= 2 if a_v = 1 dropped):", s1)
    assert s1["fail"] > 0 and s1["multi"] > 0, "mutation S1 not detected"
    for dm, name in (("Pv", "p != v dropped"), ("Pk", "k <= log2 B_e dropped")):
        sp = run(40, 7, dom=dm, stop_on_detect=True)
        print("  mutation %s (%s):" % (dm, name), sp)
        assert sp["fail"] > 0, "mutation %s not detected" % dm
    print("F3b: all checks passed; mutations M, I, S1, Pv and Pk detected")
