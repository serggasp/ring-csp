"""Check G3a: enc:assembly (weighted assembly with masses 4^i, ell_0 = 1).

Copy graphs Gamma of tiny records (2 or 3 tasks, 1 to 3 items, at most 10
vertices: anchors of mass 1, one port per item end; ports of "retained arcs"
get masses 4^i with i in {0,1,2}, permanent ports mass 1), copy paths, item
edges, a dummy path, random identifiers and item weights. For B_e in
{4, 8, 16, 32} (masses at most B_e, as 4^{h-1} <= P_{h-1} < ell^2), every edge
set T containing the copy edges, and every candidate X from a pool (the
weighted exterior data of every spanning tree, and mutants passing (E1),
(E2)), we count the full assembly data (a_v, S_v, ptr_v) satisfying
(A1)-(A4) of enc:assembly-fixed, as enc:assembly applies it:

  (A1) hosts: ptr = none, a_v = 0 only if exposed or of mass 1 (a host of
       mass 1 may take a_v = 0 or 1); other vertices: ptr != none;
  (A2) a_v = 0 => S_v = {v} and R_v empty;
  (A3) a_v = 1 => out-sets of R_v disjoint, without v, union with {v} is
       S_v; T[S_v] a tree with least weighted centroid v; Fr(S_v) (the
       weighted split, ell_0 = 1) is {v} and the received sets; and
       2^k <= m(S_v) < 2^{k+1} for every pointer (v, k);
  (A4) host of mass m': m(out_v) = m', out_v = {v} if exposed, T[out_v]
       connected, cut edges as in X.

S_v ranges over all sets of mass at most B_e containing v, connected in
Gamma, for active and inactive v alike, with |S_v| >= 2 if a_v = 1. The
pointer domain is that of the local system (p != v, 1 <= k <= floor(log2 B_e)): (v, p, k) with m(out_v) < 2^k and
(v, p) joined by a path of total mass < 2^{k+1} in a potential graph
Gamma_pot, which is Gamma plus absent potential hosted ports (extra vertices
of masses 4^i joined by copy edges to tasks and by item edges in pairs).
Expected count: 1 if T is a spanning tree whose weighted exterior data agree
with X (pieces, hosts, masses, flags, cut edges), else 0. Every pointer of
the unique completion is checked to lie in the potential pairs.

Pointer targets range over all potential vertices, absent ones included,
and the (G0) check of tab:enc-G-links (a pointer names a present slot; an
absent slot receives nothing) rejects an absent target.

Mutations (each must be detected): (I) (A2) without S_v = {v}; (S) the scale
of (A3) by cardinality in place of mass; (A) the skeleton's (A1), "a_v = 1
exactly if the mass is at least 2" (fails on a singleton piece of mass 4);
(G) the (G0) check dropped, so that a pointer may name an absent potential
vertex, whose slot no check constrains (one absent target per vertex, at its
least scale, keeps the enumeration small).  To give (G) something to find,
the candidates X also include, for every edge set T with two components O
and V - O, V - O a tree, the exterior data of T - O on Gamma - O (the
counterexample found in review); the expected count is 0.
They are used in the unmutated run and for (G) and (V) only.
Mutations of the domains (round-3 review): (1) drop |S_v| >= 2 if a_v = 1,
so a vertex may be active with S_v = {v} (overcount); (V) drop p != v, so a
pointer (v, k), which carries no link, leaves v in no R_p (a detached
candidate is accepted).
Run: python3 -I g3_a_assembly.py
"""
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f3_common as C  # noqa: E402

D = 3


def copy_graph(rng, Be):
    t = rng.choice([2, 3])
    nitems = rng.randint(1, 3)
    while t + 2 * nitems > 10:
        nitems -= 1
    items = [tuple(rng.sample(range(t), 2)) for _ in range(nitems)]
    levels = [lv for lv in (0, 1, 2) if 4 ** lv <= Be]
    verts, mass = [], []
    anchor, ports = {}, {v: [] for v in range(t)}
    for v in range(t):
        anchor[v] = len(verts)
        verts.append(("anchor", v))
        mass.append(1)
    item_mass = []
    for i, (x, y) in enumerate(items):
        lv = rng.choice(levels + [0])  # level 0 also stands for permanent ports
        item_mass.append(4 ** lv)
        for z in (x, y):
            ports[z].append(len(verts))
            verts.append(("port", i, z))
            mass.append(4 ** lv)
    n = len(verts)
    perm = list(range(n))
    rng.shuffle(perm)
    m = [0] * n
    for a in range(n):
        m[perm[a]] = mass[a]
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
    task_of = {perm[a]: (verts[a][1] if verts[a][0] == "anchor" else verts[a][2]) for a in range(n)}
    return n, edges, copy, m, task_of, t


def potential_graph(n, edges, m, task_of, t, rng, Be):
    """Gamma plus absent potential ports: returns adjacency and masses on
    vertices 0..N-1 (the first n are those of Gamma)."""
    N = n
    pm = list(m)
    E = [(e[1], e[2]) for e in edges]
    levels = [lv for lv in (0, 1, 2) if 4 ** lv <= Be]
    for _ in range(rng.randint(1, 3)):
        x, y = rng.sample(range(t), 2)
        lv = rng.choice(levels)
        px, py = N, N + 1
        N += 2
        pm += [4 ** lv, 4 ** lv]
        E.append((px, py))
        for p, task in ((px, x), (py, y)):
            # copy edges from the new port to every present vertex of its task
            for v in range(n):
                if task_of[v] == task:
                    E.append((p, v))
    adj = {v: set() for v in range(N)}
    for a, b in E:
        adj[a].add(b)
        adj[b].add(a)
    return adj, pm


def potential_pairs(adj, pm, kmax):
    """pairs[k] = set of (v, p) with pm[v] < 2^k joined by a path of total
    mass < 2^{k+1}."""
    pairs = {}
    for k in range(1, kmax + 1):
        lim = 2 ** (k + 1)
        P = set()
        for v in adj:
            if pm[v] >= 2 ** k:
                continue
            best = {v: pm[v]}
            stack = [v]
            while stack:
                x = stack.pop()
                for y in adj[x]:
                    d = best[x] + pm[y]
                    if d < lim and d < best.get(y, 10 ** 9):
                        best[y] = d
                        stack.append(y)
            for p in best:
                if p != v:
                    P.add((v, p))
        pairs[k] = P
    return pairs


def wsplit(S, adj, mass):
    c = C.least_centroid(S, adj, mass)
    return [frozenset([c])] + C.components(set(S) - {c}, adj)


def connected_sets_mass(n, adj, v, Be, mass):
    seen = {frozenset([v])}
    fr = [frozenset([v])]
    while fr:
        nxt = []
        for S in fr:
            mS = sum(mass[x] for x in S)
            for x in S:
                for y, _ in adj[x]:
                    if y not in S and mS + mass[y] <= Be:
                        S2 = S | {y}
                        if S2 not in seen:
                            seen.add(S2)
                            nxt.append(S2)
        fr = nxt
    return list(seen)


def count_assembly(n, edges, T, core, Be, mass, pairs, mut=None, record=None, npot=None):
    if npot is None:
        npot = n
    adjT = C.adj_of(n, edges, T)
    adjG = C.adj_of(n, edges, {e[0] for e in edges})
    M = {x: mass[x] for x in range(n)}

    def m_of(S):
        return sum(mass[x] for x in S)

    inactive_sets = {v: (connected_sets_mass(n, adjG, v, Be, mass) if mut == "I" else [frozenset([v])])
                     for v in range(n)}
    hosts, cuts = core
    hinfo = {h: (mu, f) for h, mu, f in hosts}
    kmax = int(math.floor(math.log2(Be)))
    candS = {v: [] for v in range(n)}
    for size in range(1 if mut == "1" else 2, n + 1):
        for S in itertools.combinations(range(n), size):
            S = frozenset(S)
            if m_of(S) > Be or not C.is_tree_on(S, adjT):
                continue
            candS[C.least_centroid(S, adjT, M)].append(S)
    Tprio = {e[0]: C.prio(e) for e in edges}

    def a4_ok(v, out):
        mu, f = hinfo[v]
        if m_of(out) != mu or (f == "exposed" and len(out) != 1):
            return False
        if len(out) > 1 and not C.is_tree_on(out, adjT):
            return False
        leaving = set()
        for x in out:
            for y, e in adjT[x]:
                if y not in out:
                    leaving.add(e[0])
        listed = set()
        for (eid, p, (a, b), (ha, hb)) in cuts:
            if ha == v and not (a in out and b not in out):
                return False
            if hb == v and not (b in out and a not in out):
                return False
            if v in (ha, hb):
                if eid not in T or Tprio[eid] != p:
                    return False
                listed.add(eid)
        return leaving == listed

    domain = {}
    for v in range(n):
        if v in hinfo:
            mu, f = hinfo[v]
            vals = []
            allow0 = True
            allow1 = f != "exposed" and mu != 1
            if mut == "A":  # skeleton's (A1): a_v = 1 exactly if mass >= 2
                allow0 = mu < 2
                allow1 = mu >= 2
            if allow1:
                vals += [(1, S) for S in candS[v] if a4_ok(v, S)]
            if allow0 and a4_ok(v, frozenset([v])):
                vals += [(0, S) for S in inactive_sets[v]]
        else:
            vals = [(0, S) for S in inactive_sets[v]] + [(1, S) for S in candS[v]]
        domain[v] = vals
    order = sorted(range(n), key=lambda v: (v not in hinfo, len(domain[v])))
    fr_cache = {}

    def frontier(S):
        if S not in fr_cache:
            fr_cache[S] = wsplit(S, adjT, M)
        return fr_cache[S]

    def scale(S):
        return int(math.floor(math.log2(len(S) if mut == "S" else m_of(S))))

    total = 0
    assign = {}

    def norm(val):
        return val if val[0] == 1 else (0, None)

    def requirements(v, val):
        a, S = val
        reqs = []
        if a == 1:
            for F in frontier(S):
                if F == frozenset([v]):
                    continue
                if len(F) >= 2:
                    reqs.append((C.least_centroid(F, adjT, M), (1, F)))
                elif mut != "1":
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
            # pointer targets range over all potential vertices, absent
            # ones (p >= n) included; the (G0) check rejects an absent
            # target, and mutation G drops it: an absent slot is then
            # constrained by nothing, so it takes any received set
            if mut == "V":
                # self-pointers, outside the domain p != v; they carry no link
                lst += [(w, k) for k in range(1, kmax + 1) if m_of(out[w]) < 2 ** k]
            for p in range(npot):
                if p == w:
                    continue
                if p >= n:
                    if mut != "G":
                        continue        # (G0): a pointer names a present slot
                    # one absent target per w (the least one, at its
                    # least scale) keeps the enumeration small
                    if not any(q >= n for q, _k in lst):
                        for k in range(1, kmax + 1):
                            if m_of(out[w]) < 2 ** k and (w, p) in pairs[k]:
                                lst.append((p, k))
                                break
                    continue
                if assign[p][0] != 1:
                    continue
                Sp = assign[p][1]
                k = scale(Sp)
                if not (1 <= k <= kmax and m_of(out[w]) < 2 ** k and (w, p) in pairs[k]):
                    continue
                if out[w] not in frontier(Sp):
                    continue
                lst.append((p, k))
            if not lst:
                return 0, None
            cands[w] = lst
        cnt, last = 0, None
        ws = list(range(n))
        for choice in itertools.product(*[cands[w] for w in ws]):
            ptr = dict(zip(ws, choice))
            R = {v: [w for w in ws if ptr[w] is not None and ptr[w][0] == v and w != v]
                 for v in range(n)}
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
                if sets and sum(len(X) for X in sets) != len(frozenset().union(*sets)):
                    ok = False
                    break
                if frozenset([v]).union(*sets) != Sv:
                    ok = False
                    break
                if sorted(map(sorted, frontier(Sv))) != sorted(map(sorted, [frozenset([v])] + sets)):
                    ok = False
                    break
                for w in R[v]:
                    k = ptr[w][1]
                    sz = len(Sv) if mut == "S" else m_of(Sv)
                    if not (2 ** k <= sz < 2 ** (k + 1)):
                        ok = False
                if not ok:
                    break
            if ok:
                cnt += 1
                last = ptr
        return cnt, last

    def rec(i, req):
        nonlocal total
        if i == len(order):
            c, ptr = pointers_count()
            total += c
            if c and record is not None:
                record.append(ptr)
            return
        v = order[i]
        for val in domain[v]:
            if v in req and req[v] != norm(val):
                continue
            ok = True
            newreq = dict(req)
            for w, r in requirements(v, val):
                if (w in newreq and newreq[w] != r) or (w in assign and norm(assign[w]) != r):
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


def mutants(core, n, rng):
    hosts, cuts = core
    out = []
    for i, (h, mu, f) in enumerate(hosts):
        nh = list(hosts)
        nh[i] = (h, mu, "small" if f == "exposed" else "exposed")
        out.append((tuple(sorted(nh)), cuts))
    for i, (h, mu, f) in enumerate(hosts):
        for h2 in range(n):
            if any(h2 == hh for hh, _, _ in hosts):
                continue
            nh = list(hosts)
            nh[i] = (h2, mu, f)
            nc = tuple(sorted((e, p, ab, tuple(h2 if x == h else x for x in hh)) for e, p, ab, hh in cuts))
            out.append((tuple(sorted(nh)), nc))
    rng.shuffle(out)
    return out[:6]


def exposure_on(V, adj, mass, Be):
    """C.exposure restricted to the vertex set V (closed under adj)."""
    pieces = []

    def rec(S):
        if sum(mass[x] for x in S) <= Be:
            pieces.append((C.least_centroid(S, adj, mass), frozenset(S), "small"))
            return
        c = C.least_centroid(S, adj, mass)
        pieces.append((c, frozenset([c]), "exposed"))
        for K in C.components(set(S) - {c}, adj):
            rec(K)

    rec(set(V))
    return pieces


def detached_cores(n, adjT, M, Be):
    """For an edge set T with a component O whose complement is connected
    under T and a tree: the exterior data of the spanning tree T - O of Gamma - O.  A
    term with these data and T would need the vertices of O to point
    outside the present part, which (G0) forbids; expected count 0."""
    out = []
    comps = C.components(range(n), adjT)
    if len(comps) != 2:
        return out
    for O in comps:
        V = [x for x in range(n) if x not in O]
        adjR = {x: [(y, e) for y, e in adjT[x] if y not in O] for x in V}
        if not C.is_tree_on(set(V), adjR):
            continue
        out.append(C.core_of(exposure_on(V, adjR, M, Be), adjR, M))
    return out


def run(ngraphs, seed, mut=None, stop_on_detect=False):
    rng = random.Random(seed)
    st = {"cases": 0, "trees": 0, "fail": 0, "multi": 0, "single_heavy": 0}
    for _ in range(ngraphs):
        Be = rng.choice([4, 8, 16, 32])
        n, edges, copy, mass, task_of, t = copy_graph(rng, Be)
        M = {x: mass[x] for x in range(n)}
        padj, pm = potential_graph(n, edges, mass, task_of, t, rng, Be)
        kmax = int(math.floor(math.log2(Be)))
        pairs = potential_pairs(padj, pm, kmax)
        sts = C.spanning_trees(n, edges, copy)
        noncopy = [e[0] for e in edges if e[0] not in copy]
        pool = []
        for T2 in sts:
            adj2 = C.adj_of(n, edges, T2)
            core = C.core_of(C.exposure(n, adj2, M, Be), adj2, M)
            if core not in pool:
                pool.append(core)
        extra = []
        for core in list(pool):
            for mc in mutants(core, n, rng):
                if C.check_E1(mc) and C.check_E2(mc, Be) and mc not in pool and mc not in extra:
                    extra.append(mc)
        pool += extra[:6]
        for mask in range(1 << len(noncopy)):
            T = frozenset(copy | {noncopy[i] for i in range(len(noncopy)) if (mask >> i) & 1})
            adjT = C.adj_of(n, edges, T)
            is_st = len(T) == n - 1 and len(C.components(range(n), adjT)) == 1
            tcore = None
            if is_st:
                pcs = C.exposure(n, adjT, M, Be)
                tcore = C.core_of(pcs, adjT, M)
                if any(len(P) == 1 and M[h] >= 2 and f == "small" for h, P, f in pcs):
                    st["single_heavy"] += 1
            # the detached candidates are for the unmutated run and mutation G
            # (with mutation I they make the enumeration of S_v explode)
            extra_cores = [] if (is_st or mut not in (None, "G", "V")) else \
                [c for c in detached_cores(n, adjT, M, Be)
                                            if c not in pool]
            for core in pool + extra_cores:
                recd = []
                cnt = count_assembly(n, edges, T, core, Be, mass, pairs, mut=mut, record=recd,
                                     npot=len(padj))
                exp = 1 if (is_st and core == tcore) else 0
                st["cases"] += 1
                st["trees"] += exp
                if cnt == 1 and mut is None:
                    # every pointer lies in the potential pairs of its scale
                    for w, pk in recd[0].items():
                        if pk is not None:
                            assert (w, pk[0]) in pairs[pk[1]]
                            assert pk[0] < n, "a pointer names an absent vertex"
                if cnt != exp:
                    st["fail"] += 1
                    st["multi"] += cnt > 1
                    if stop_on_detect:
                        return st
    return st


if __name__ == "__main__":
    s = run(60, 11)
    print("G3a weighted assembly:", s)
    assert s["fail"] == 0 and s["trees"] > 0 and s["single_heavy"] > 0, "G3a FAILED"
    for mut, name in (("I", "S_v free when a_v = 0"), ("S", "scales by cardinality"),
                      ("A", "skeleton's (A1): a_v = 1 iff mass >= 2"),
                      ("G", "(G0) dropped: pointers may name absent vertices"),
                      ("1", "|S_v| >= 2 if a_v = 1 dropped"),
                      ("V", "p != v dropped")):
        sm = run(60, 11, mut=mut, stop_on_detect=True)
        print("  mutation %s (%s):" % (mut, name), sm)
        assert sm["fail"] > 0, "mutation %s not detected" % mut
    print("G3a: all checks passed; mutations I, S, A, G, 1 and V detected")
