"""Shared helpers for the F3 checks (exposure, assembly, naming, pins).

Graphs: vertices 0..n-1 (the identifier order); edges are tuples
(eid, a, b, weight); the priority of an edge is (weight, eid). A cutoff is
a priority or (j, INF), which lies above the priorities of weight <= j.
Everything here follows the definitions of sec:own-encoding (main.tex) (enc:def-exposure,
enc:exposure, the assembly conditions (A1)-(A4)); nothing is imported from
the lemmas being checked.
"""
import itertools

INF = float("inf")


def adj_of(n, edges, eids):
    adj = {v: [] for v in range(n)}
    for e in edges:
        if e[0] in eids:
            adj[e[1]].append((e[2], e))
            adj[e[2]].append((e[1], e))
    return adj


def components(vertices, adj, keep=lambda e: True):
    vertices = set(vertices)
    seen, comps = set(), []
    for s in sorted(vertices):
        if s in seen:
            continue
        comp, stack = {s}, [s]
        seen.add(s)
        while stack:
            x = stack.pop()
            for y, e in adj[x]:
                if y in vertices and y not in seen and keep(e):
                    seen.add(y)
                    comp.add(y)
                    stack.append(y)
        comps.append(frozenset(comp))
    return comps


def is_tree_on(S, adj):
    """T[S] is a tree (connected, |E| = |S|-1)."""
    S = set(S)
    m = sum(1 for x in S for y, e in adj[x] if y in S) // 2
    return len(components(S, adj)) == 1 and m == len(S) - 1


def centroids(S, adj, mass):
    tot = sum(mass[x] for x in S)
    out = []
    for c in sorted(S):
        comps = components(set(S) - {c}, adj)
        if all(2 * sum(mass[x] for x in K) <= tot for K in comps):
            out.append(c)
    return out


def least_centroid(S, adj, mass):
    return centroids(S, adj, mass)[0]


def prio(e):
    return (e[3], e[0])


def above(e, theta):
    return prio(e) > theta


# ---------------------------------------------------------------- exposure

def exposure(n, adj, mass, Be):
    """Pieces of the exposure: list of (host, frozenset, flag)."""
    pieces = []

    def rec(S):
        if sum(mass[x] for x in S) <= Be:
            pieces.append((least_centroid(S, adj, mass), frozenset(S), "small"))
            return
        c = least_centroid(S, adj, mass)
        pieces.append((c, frozenset([c]), "exposed"))
        for K in components(set(S) - {c}, adj):
            rec(K)

    rec(set(range(n)))
    return pieces


def core_of(pieces, adj, mass):
    """Exterior data without compressed trees and statuses."""
    host_of = {}
    for h, P, f in pieces:
        for x in P:
            host_of[x] = h
    hosts = tuple(sorted((h, sum(mass[x] for x in P), f) for h, P, f in pieces))
    cuts = set()
    for x in adj:
        for y, e in adj[x]:
            if host_of[x] != host_of[y]:
                a, b = e[1], e[2]
                cuts.add((e[0], prio(e), (a, b), (host_of[a], host_of[b])))
    return hosts, tuple(sorted(cuts))


def quotient_components(hostset, cuts):
    """Components of the quotient restricted to hostset."""
    nb = {h: set() for h in hostset}
    for (_, _, _, (ha, hb)) in cuts:
        if ha in hostset and hb in hostset:
            nb[ha].add(hb)
            nb[hb].add(ha)
    seen, comps = set(), []
    for s in sorted(hostset):
        if s in seen:
            continue
        comp, stack = {s}, [s]
        seen.add(s)
        while stack:
            x = stack.pop()
            for y in nb[x]:
                if y not in seen:
                    seen.add(y)
                    comp.add(y)
                    stack.append(y)
        comps.append(frozenset(comp))
    return comps


def check_E1(core):
    hosts, cuts = core
    hs = [h for h, _, _ in hosts]
    if len(set(hs)) != len(hs):
        return False
    if any(ha == hb for (_, _, _, (ha, hb)) in cuts):
        return False
    if len(cuts) != len(hs) - 1:
        return False
    return len(quotient_components(set(hs), cuts)) == 1


def check_E2(core, Be, mutate_no_tie=False):
    hosts, cuts = core
    hmass = {h: m for h, m, _ in hosts}
    hflag = {h: f for h, _, f in hosts}

    def passes(Q):
        mQ = sum(hmass[h] for h in Q)
        if mQ <= Be:
            return len(Q) == 1 and hflag[next(iter(Q))] == "small"
        cands = []
        for c in sorted(Q):
            if hflag[c] != "exposed":
                continue
            ok = True
            for K in quotient_components(set(Q) - {c}, cuts):
                mK = sum(hmass[h] for h in K)
                if 2 * mK > mQ:
                    ok = False
                    break
                if 2 * mK == mQ and not mutate_no_tie:
                    # endpoint in K of the cut edge between c and K
                    ends = [(a if ha in K else b) for (_, _, (a, b), (ha, hb)) in cuts
                            if (ha == c and hb in K) or (hb == c and ha in K)]
                    if len(ends) != 1 or not c < ends[0]:
                        ok = False
                        break
            if ok:
                cands.append(c)
        if not cands:
            return False
        c = cands[0]
        return all(passes(K) for K in quotient_components(set(Q) - {c}, cuts))

    return passes(frozenset(h for h, _, _ in hosts))


# ------------------------------------------------- compressed trees, names

def steiner_compressed(P, terminals, adj):
    """Compressed tree of piece Pi (P in the code): (vertex set, list of (a, b, label))."""
    P = set(P)
    terminals = set(terminals)
    if not terminals:
        return frozenset(), []
    # least subtree containing the terminals: prune non-terminal leaves
    S = set(P)
    changed = True
    while changed:
        changed = False
        for x in sorted(S):
            if x in terminals:
                continue
            deg = sum(1 for y, e in adj[x] if y in S)
            if deg <= 1:
                S.remove(x)
                changed = True
    keep = {x for x in S if x in terminals or sum(1 for y, e in adj[x] if y in S) >= 3}
    cedges = []
    done = set()
    for a in sorted(keep):
        for y, e in adj[a]:
            if y not in S or e[0] in done:
                continue
            # walk from a through suppressed vertices
            path_edges = [e]
            prev, cur = a, y
            while cur not in keep:
                nxt = [(z, f) for z, f in adj[cur] if z in S and z != prev]
                assert len(nxt) == 1
                prev, (cur, f) = cur, nxt[0]
                path_edges.append(f)
            for f in path_edges:
                done.add(f[0])
            lab = min(prio(f) for f in path_edges)
            cedges.append((min(a, cur), max(a, cur), lab))
    return frozenset(keep), sorted(cedges)


def exterior_graph(pieces, adj, cuts):
    """Vertices and labelled edges of Ext(T); also terminal sets per host."""
    term = {h: set() for h, _, _ in pieces}
    for (_, _, (a, b), (ha, hb)) in cuts:
        term[ha].add(a)
        term[hb].add(b)
    V, E, comp = set(), [], {}
    for h, P, _ in pieces:
        kv, ce = steiner_compressed(P, term[h], adj)
        comp[h] = (kv, ce)
        V |= kv
        E += ce
    for (eid, p, (a, b), _) in cuts:
        E.append((min(a, b), max(a, b), p))
    return V, E, term, comp


def comps_labelled(V, E, theta):
    nb = {v: set() for v in V}
    for a, b, lab in E:
        if lab > theta:
            nb[a].add(b)
            nb[b].add(a)
    seen, out = set(), []
    for s in sorted(V):
        if s in seen:
            continue
        c, st = {s}, [s]
        seen.add(s)
        while st:
            x = st.pop()
            for y in nb[x]:
                if y not in seen:
                    seen.add(y)
                    c.add(y)
                    st.append(y)
        out.append(frozenset(c))
    return out


def status(X, pins, j):
    bits = {b for x in X for (jj, b) in pins.get(x, ()) if jj == j}
    if not bits:
        return "none"
    if len(bits) == 1:
        return next(iter(bits))
    return "conflict"


def combine(sts):
    bits, conf = set(), False
    for s in sts:
        if s == "conflict":
            conf = True
        elif s != "none":
            bits.add(s)
    if conf or len(bits) == 2:
        return "conflict"
    return bits.pop() if bits else "none"


def name_direct(n, adj, theta, x, terminals_all):
    K = [C for C in components(range(n), adj, keep=lambda e: above(e, theta)) if x in C][0]
    t = sorted(K & terminals_all)
    return t[0] if t else min(K)


def name_local(adj, theta, x, P, termP, V, E, terminals_all):
    """nu_theta(x) computed from T[Pi], the terminals of Pi and Ext(T)."""
    C = [C for C in components(P, adj, keep=lambda e: above(e, theta)) if x in C][0]
    tC = C & termP
    if not tC:
        return min(C)
    t0 = min(tC)
    K = [k for k in comps_labelled(V, E, theta) if t0 in k][0]
    return min(z for z in K if z in terminals_all)


# --------------------------------------------------- decomposition tree

def split(S, adj):
    c = least_centroid(S, adj, {x: 1 for x in adj})
    return c, [frozenset([c])] + components(set(S) - {c}, adj)


def frontier(S, adj, ell0):
    """Leaves of the decomposition tree of S cut at depth ell0."""
    out = []

    def rec(X, d):
        if len(X) == 1 or d == ell0:
            out.append(frozenset(X))
            return
        _, ch = split(X, adj)
        for Y in ch:
            rec(Y, d + 1)

    rec(frozenset(S), 0)
    return out


def spanning_trees(n, edges, forced):
    """All spanning trees containing the edges with ids in forced."""
    free = [e for e in edges if e[0] not in forced]
    need = n - 1 - len(forced)
    res = []
    for comb in itertools.combinations(free, need):
        ids = set(forced) | {e[0] for e in comb}
        adj = adj_of(n, edges, ids)
        if len(components(range(n), adj)) == 1:
            res.append(frozenset(ids))
    return res


def dist_matrix(n, edges):
    adj = adj_of(n, edges, {e[0] for e in edges})
    D = [[INF] * n for _ in range(n)]
    for s in range(n):
        D[s][s] = 0
        fr = [s]
        while fr:
            nf = []
            for x in fr:
                for y, _ in adj[x]:
                    if D[s][y] == INF:
                        D[s][y] = D[s][x] + 1
                        nf.append(y)
            fr = nf
    return D
