"""Check F3a: enc:exposure (centroids, exterior check, terminals, names, pins).

For random trees of maximum degree 3 with unit masses and with masses 4^i,
random priorities and pins, and small B_e:
  (1) among all candidates that satisfy the realisation hypotheses of
      enc:exposure (iii) (every partition into subtrees, hosts the least
      centroids, every flag allowed on singletons), (E1)+(E2) accept exactly
      the true exposure;
  (2) compressed trees keep the connectivity of terminals at every cutoff;
  (3) the names computed piece-locally (enc:exposure (v)) equal the direct
      names nu_theta, and they are injective on components;
  (4) pin-consistency and F from local and exterior counts (enc:exposure
      (vi)) equal the direct ones.
Mutations: (M1) drop the tie rule of (E2); (M2) label compressed edges by the
largest priority; (M3) name terminal components by their least vertex.
Each mutation must be detected. Run: python3 -I f3_a_exposure.py
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f3_common as C  # noqa: E402

D = 3


def random_tree(n, rng):
    deg = [0] * n
    edges = []
    for v in range(1, n):
        p = rng.choice([u for u in range(v) if deg[u] < 3])
        deg[p] += 1
        deg[v] += 1
        edges.append((p, v))
    perm = list(range(n))
    rng.shuffle(perm)
    ids = rng.sample(range(100), len(edges))
    return [(ids[i], perm[a], perm[b], rng.randint(0, D + 1)) for i, (a, b) in enumerate(edges)]


def candidates(n, edges, adj, mass):
    """All candidates satisfying the realisation hypotheses."""
    out = []
    m = len(edges)
    for mask in range(1 << m):
        keep = {edges[i][0] for i in range(m) if not (mask >> i) & 1}
        badj = C.adj_of(n, edges, keep)
        blocks = C.components(range(n), badj)
        singles = [B for B in blocks if len(B) == 1]
        for fl in range(1 << len(singles)):
            pieces = []
            si = 0
            for B in blocks:
                h = C.least_centroid(B, adj, mass)
                if len(B) == 1:
                    f = "exposed" if (fl >> si) & 1 else "small"
                    si += 1
                else:
                    f = "small"
                pieces.append((h, B, f))
            out.append(C.core_of(pieces, adj, mass))
    return out


def run(trials, seed, mut=None):
    rng = random.Random(seed)
    fails = {"E": 0, "iv": 0, "v": 0, "vi": 0}
    nE = 0
    for t in range(trials):
        n = rng.randint(1, 9)
        edges = random_tree(n, rng)
        adj = C.adj_of(n, edges, {e[0] for e in edges})
        if rng.random() < 0.5:
            mass = {v: 1 for v in range(n)}
        else:
            mass = {v: 4 ** rng.randint(0, 2) for v in range(n)}
        Be = rng.randint(1, max(1, sum(mass.values()) // 2))
        pieces = C.exposure(n, adj, mass, Be)
        true_core = C.core_of(pieces, adj, mass)
        # (1)
        acc = [c for c in candidates(n, edges, adj, mass)
               if C.check_E1(c) and C.check_E2(c, Be, mutate_no_tie=(mut == "M1"))]
        nE += 1
        if acc != [true_core]:
            fails["E"] += 1
        # (2)
        cuts = true_core[1]
        V, E, term, comp = C.exterior_graph(pieces, adj, cuts)
        if mut == "M2":
            E = [(a, b, max(C.prio(f) for f in edges)) if (a, b, lab) not in
                 [(min(x[1], x[2]), max(x[1], x[2]), C.prio(x)) for x in edges] else (a, b, lab)
                 for a, b, lab in E]
        terminals = set().union(*term.values()) if term else set()
        thetas = [C.prio(e) for e in edges] + [(j, C.INF) for j in range(0, D + 2)] + [(-1, 0)]
        for th in thetas:
            Tc = C.components(range(n), adj, keep=lambda e: C.above(e, th))
            Xc = C.comps_labelled(V, E, th)
            for a in terminals:
                for b in terminals:
                    j1 = any(a in K and b in K for K in Tc)
                    j2 = any(a in K and b in K for K in Xc)
                    if j1 != j2:
                        fails["iv"] += 1
        # (3)
        host_of = {x: h for h, P, f in pieces for x in P}
        Pof = {h: P for h, P, f in pieces}
        for th in thetas:
            Tc = C.components(range(n), adj, keep=lambda e: C.above(e, th))
            names = {}
            for x in range(n):
                nd = C.name_direct(n, adj, th, x, terminals)
                h = host_of[x]
                if mut == "M3":
                    Cx = [K for K in C.components(Pof[h], adj, keep=lambda e: C.above(e, th)) if x in K][0]
                    Kx = [K for K in Tc if x in K][0]
                    nl = min(Kx) if Cx & term[h] else min(Cx)
                else:
                    nl = C.name_local(adj, th, x, Pof[h], term[h], V, E, terminals)
                if nd != nl:
                    fails["v"] += 1
                names.setdefault(nl, set()).add([K for K in Tc if x in K][0])
            if any(len(s) > 1 for s in names.values()):
                fails["v"] += 1
        # (4)
        pins = {}
        for x in range(n):
            if rng.random() < 0.5:
                pins[x] = {(rng.randint(1, D), rng.randint(0, 1))}
        Fd, okd = 0, True
        for j in range(1, D + 1):
            for K in C.components(range(n), adj, keep=lambda e, j=j: e[3] > j):
                s = C.status(K, pins, j)
                okd &= s != "conflict"
                Fd += s == "none"
        Fl, okl = 0, True
        tstat = {}
        for h, P, f in pieces:
            for j in range(1, D + 1):
                for K in C.components(P, adj, keep=lambda e, j=j: e[3] > j):
                    s = C.status(K, pins, j)
                    if not (K & term[h]):
                        okl &= s != "conflict"
                        Fl += s == "none"
                    for tt in K & term[h]:
                        tstat[(tt, j)] = s
        Fe = 0
        for j in range(1, D + 1):
            for K in C.comps_labelled(V, E, (j, C.INF)):
                ts = [tt for tt in K if tt in terminals]
                if not ts:
                    continue
                s = C.combine(tstat[(tt, j)] for tt in ts)
                okl &= s != "conflict"
                Fe += s == "none"
        if okd != okl or (okd and Fd != Fl + Fe):
            fails["vi"] += 1
    return nE, fails


if __name__ == "__main__":
    n, fails = run(300, 1)
    print("F3a exposure:", n, "trees; failures", fails)
    assert all(v == 0 for v in fails.values()), "F3a FAILED"
    for m, key in (("M1", "E"), ("M2", "iv"), ("M3", "v")):
        _, f = run(300, 1, mut=m)
        print(f"  mutation {m}: failures {f}")
        assert f[key] > 0, f"mutation {m} not detected"
    print("F3a: all checks passed; all mutations detected")
