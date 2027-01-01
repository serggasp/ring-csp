#!/usr/bin/env python3
"""Exhaustive checks, on small random instances, of identities of main.tex.

Each check is named by the LaTeX label of the statement it tests and follows
the formulation of the manuscript, not that of earlier drafts.  Ring
elements are random small integers, so a pass is evidence for the identity and
not a proof.  The checks prop:cycle-weights and thm:modular test statements
that are no longer in the paper; they are kept as
tests of the identities behind the remaining text.  Run:  python3 checks/identities.py   (about one minute).

Four variable names are older than the letters of the manuscript: tau[v] is
Psi_v = psi_v bar psi_v, N in check_grassmann is the number Y of generators,
Q in check_regular is the modulus N of cor:regular-tutte, and N in
check_components is the number |X| of Boolean variables.
"""
import itertools
import random
import sys
from fractions import Fraction
from math import comb, prod

random.seed(20261224)


# ---------------------------------------------------------------- Grassmann
# An element is a dict {mask: coefficient}; bit g of the mask stands for the
# generator with index g, and a monomial lists its generators in increasing
# order of the index.

def gmul(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            if ma & mb:
                continue
            swaps, t = 0, mb
            while t:
                low = t & -t
                swaps += bin(ma >> low.bit_length()).count("1")
                t ^= low
            c = -ca * cb if swaps & 1 else ca * cb
            if c:
                out[ma | mb] = out.get(ma | mb, 0) + c
    return out


def gadd(*elements):
    out = {}
    for a in elements:
        for m, c in a.items():
            out[m] = out.get(m, 0) + c
    return out


def gscale(a, c):
    return {m: c * v for m, v in a.items()}


def gprod(elements):
    out = {0: 1}
    for a in elements:
        out = gmul(out, a)
    return out


def gen(g):
    return {1 << g: 1}


def berezin(a, n_generators):
    return a.get((1 << n_generators) - 1, 0)


def subsets(items):
    items = list(items)
    for r in range(len(items) + 1):
        yield from itertools.combinations(items, r)


def intervals(n, parts):
    """A random partition of range(n) into at most `parts` intervals."""
    cuts = sorted(random.sample(range(1, n), min(parts - 1, n - 1))) if n > 1 else []
    group, k = [], 0
    for i in range(n):
        if k < len(cuts) and i == cuts[k]:
            k += 1
        group.append(k)
    return group


# ------------------------------------------------------------ thm:grassmann
def check_grassmann(trials=250):
    """eq:owner-expansion and the factorisation over count arrays.

    The sum over the arrays nu of (-1)^{chi(nu)} Z(I_nu) is evaluated by
    enumerating the assignments of the variables and of the port variables;
    each of them satisfies the indicators of exactly one array nu."""
    bad = 0
    for _ in range(trials):
        nx = random.randint(1, 3)
        N = random.randint(1, 5)
        nc = random.randint(1, 4)
        cons = []
        for _c in range(nc):
            scope = sorted(random.sample(range(nx), random.randint(0, min(2, nx))))
            gens = sorted(random.sample(range(N), random.randint(0, min(3, N))))
            coeff = {}
            for y in itertools.product(range(2), repeat=len(scope)):
                for I in subsets(gens):
                    if random.random() < 0.8:
                        coeff[(y, I)] = random.randint(-2, 2)
            cons.append((scope, gens, coeff))
        # direct evaluation of the partition function
        direct = 0
        for phi in itertools.product(range(2), repeat=nx):
            elems = []
            for scope, gens, coeff in cons:
                y = tuple(phi[x] for x in scope)
                e = {}
                for I in subsets(gens):
                    c = coeff.get((y, I), 0)
                    if c:
                        e[sum(1 << g for g in I)] = c
                elems.append(e)
            direct += berezin(gprod(elems), N)
        # evaluation through the Ring CSPs of the proof
        cgroup = intervals(nc, random.randint(1, 3))
        ggroup = intervals(N, random.randint(1, 3))
        ports = [(c, g) for c in range(nc) for g in cons[c][1]]
        via = 0
        for phi in itertools.product(range(2), repeat=nx):
            for bits in itertools.product(range(2), repeat=len(ports)):
                on = [p for p, b in zip(ports, bits) if b]
                # generator groups: every generator has exactly one owner
                if sorted(g for _c, g in on) != list(range(N)):
                    continue
                value = 1
                for c, (scope, gens, coeff) in enumerate(cons):
                    I = tuple(g for cc, g in on if cc == c)
                    value *= coeff.get((tuple(phi[x] for x in scope), I), 0)
                if value == 0:
                    continue
                i_F = sum(1 for (c, g) in on for (c2, g2) in on
                          if c < c2 and cgroup[c] == cgroup[c2] and g > g2)
                j_H = sum(1 for (c, g) in on for (c2, g2) in on
                          if c < c2 and cgroup[c] != cgroup[c2]
                          and g > g2 and ggroup[g] == ggroup[g2])
                nu = {}
                for c, g in on:
                    key = (cgroup[c], ggroup[g])
                    nu[key] = nu.get(key, 0) + 1
                chi = sum(v * v2 for (F, H), v in nu.items()
                          for (F2, H2), v2 in nu.items() if F < F2 and H > H2)
                via += value * (-1) ** (i_F + j_H + chi)
        bad += direct != via
    return trials, bad


# ---------------------------------------------------------- graph utilities
def components(n, edges):
    """Components of the graph on range(n); returns a list of vertex lists."""
    parent = list(range(n))

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for u, v in edges:
        parent[find(u)] = find(v)
    comps = {}
    for v in range(n):
        comps.setdefault(find(v), []).append(v)
    return list(comps.values())


def random_multigraph(n, m, loops=True):
    edges = []
    for _ in range(m):
        u, v = random.randrange(n), random.randrange(n)
        while not loops and u == v:
            u, v = random.randrange(n), random.randrange(n)
        edges.append((u, v))
    return edges


# ----------------------------------------------------------- thm:two-weights
def cycle_weight(cycle_edges, edges, b, c):
    """zeta_C = 2 - h_C - h'_C for the cycle with the given edge indices."""
    if len(cycle_edges) == 1:
        e = cycle_edges[0]
        return 2 - c[e] - b[e]
    e0 = cycle_edges[0]
    start, at = edges[e0]
    h, h2, prev = c[e0], b[e0], e0
    at = edges[e0][1]
    while at != start:
        e = next(f for f in cycle_edges if f != prev and at in edges[f])
        tail, head = edges[e]
        if tail == at:
            h, h2, at = h * c[e], h2 * b[e], head
        else:
            h, h2, at = h * b[e], h2 * c[e], tail
        prev = e
    return 2 - h - h2


def pseudoforest_value(n, edges, A, t, b, c):
    """t^{tr(A)} times the product of the cycle weights, or 0."""
    value = 1
    sub = [edges[e] for e in A]
    for comp in components(n, sub):
        inside = [e for e in A if edges[e][0] in comp]
        if len(inside) == len(comp) - 1:
            value *= t
        elif len(inside) == len(comp):
            live = list(inside)
            while True:
                deg = {}
                for e in live:
                    u, v = edges[e]
                    deg[u] = deg.get(u, 0) + 1
                    deg[v] = deg.get(v, 0) + 1
                leaf = [e for e in live
                        if edges[e][0] != edges[e][1]
                        and (deg[edges[e][0]] == 1 or deg[edges[e][1]] == 1)]
                if not leaf:
                    break
                live = [e for e in live if e not in leaf]
            value *= cycle_weight(live, edges, b, c)
        else:
            return 0
    return value


def check_two_weights(trials=120):
    """The pseudoforest identity, for every edge subset, with loops and
    parallel edges; generators psi_1, bar psi_1, psi_2, ... in this order."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(1, 5)
        m = random.randint(0, 6)
        edges = random_multigraph(n, m)          # (tail, head)
        t = random.randint(-3, 3)
        b = [random.randint(-3, 3) for _ in edges]
        c = [random.randint(-3, 3) for _ in edges]
        psi = [gen(2 * v) for v in range(n)]
        bpsi = [gen(2 * v + 1) for v in range(n)]
        tau = [gmul(psi[v], bpsi[v]) for v in range(n)]
        vertex_part = gprod(gadd({0: 1}, gscale(tau[v], t)) for v in range(n))
        Q = []
        for e, (u, v) in enumerate(edges):
            Q.append(gadd(tau[u], tau[v],
                          gscale(gmul(psi[u], bpsi[v]), -c[e]),
                          gscale(gmul(psi[v], bpsi[u]), -b[e]),
                          gscale(gmul(tau[u], tau[v]), -t)))
        for A in subsets(range(m)):
            lhs = berezin(gmul(vertex_part, gprod(Q[e] for e in A)), 2 * n)
            rhs = pseudoforest_value(n, edges, A, t, b, c)
            total += 1
            bad += lhs != rhs
    return total, bad


# -------------------------------------------------------- prop:cycle-weights
def check_cycle_weights(trials=150):
    bad = 0
    for _ in range(trials):
        while True:
            n = random.randint(1, 4)
            arcs = [(x, y) for x in range(n) for y in range(n)
                    if random.random() < 0.6]
            if all(any(a[0] == x for a in arcs) and any(a[1] == x for a in arcs)
                   for x in range(n)):
                break
        k = random.randint(1, 3)
        eps = [random.choice((1, -1)) for _ in range(k)]
        alpha = [{a: random.randint(-3, 3) for a in arcs} for _ in range(k)]
        # left-hand side: cycle covers are permutations along arcs
        lhs = 0
        arcset = set(arcs)
        for pi in itertools.permutations(range(n)):
            if any((x, pi[x]) not in arcset for x in range(n)):
                continue
            term, seen = 1, set()
            for x in range(n):
                if x in seen:
                    continue
                cyc, y = [], x
                while y not in seen:
                    seen.add(y)
                    cyc.append(y)
                    y = pi[y]
                term *= sum(eps[s] * prod(alpha[s][(v, pi[v])] for v in cyc)
                            for s in range(k))
            lhs += term
        # right-hand side: the instance of Grassmann Ring CSP of the proof
        psi = [gen(2 * v) for v in range(n)]
        bpsi = [gen(2 * v + 1) for v in range(n)]
        rhs = 0
        for z in itertools.product(range(2), repeat=len(arcs)):
            on = [a for a, bit in zip(arcs, z) if bit]
            if any(sum(1 for a in on if a[1] == x) != 1 for x in range(n)):
                continue
            if any(sum(1 for a in on if a[0] == x) != 1 for x in range(n)):
                continue          # the vertex constraints have value 0
            out = {a[0]: a for a in on}
            for sym in itertools.product(range(k), repeat=n):
                if any(sym[x] != sym[y] for x, y in on):
                    continue
                elems = []
                for x in range(n):
                    a = out[x]
                    s = sym[x]
                    if eps[s] == 1:
                        elems.append(gscale(gmul(psi[x], bpsi[x]), alpha[s][a]))
                    else:
                        elems.append(gscale(gmul(psi[x], bpsi[a[1]]), -alpha[s][a]))
                rhs += berezin(gprod(elems), 2 * n)
        bad += lhs != rhs
    return trials, bad


# ---------------------------------------------------------------- prop:bases
def det(M):
    n = len(M)
    if n == 0:
        return 1
    total = 0
    for pi in itertools.permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i) if pi[j] > pi[i])
        total += (-1) ** inv * prod(M[i][pi[i]] for i in range(n))
    return total


def check_bases(trials=150):
    bad = total = 0
    for _ in range(trials):
        r = random.randint(1, 3)
        k = random.randint(1, 3)
        m = random.randint(1, 5)
        A = [[[random.randint(-2, 2) for _e in range(m)] for _j in range(r)]
             for _i in range(k)]
        a = [[gadd(*[gscale(gen(i * r + j), A[i][j][e]) for j in range(r)])
              for i in range(k)] for e in range(m)]
        for F in subsets(range(m)):
            lhs = berezin(gprod(a[e][i] for e in F for i in range(k)), k * r)
            if len(F) == r:
                rhs = (-1) ** (comb(k, 2) * comb(r, 2)) * prod(
                    det([[A[i][j][e] for e in F] for j in range(r)])
                    for i in range(k))
            else:
                rhs = 0
            total += 1
            bad += lhs != rhs
    return total, bad


# --------------------------------------------------------------- thm:modular
def tutte(n, edges, x, y):
    kE = len(components(n, edges))
    total = 0
    for A in subsets(range(len(edges))):
        kA = len(components(n, [edges[e] for e in A]))
        total += (x - 1) ** (kA - kE) * (y - 1) ** (len(A) - n + kA)
    return total


def check_modular(trials=60):
    """T(G;x,y) mod N from the colouring sum eq:potts over Z/dN."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(1, 3)
        edges = random_multigraph(n, random.randint(0, 5))
        kE = len(components(n, edges))
        for N in (2, 3, 4):
            for x in range(-2, 3):
                for y in range(-2, 3):
                    a = (x - 1) % N or N
                    b = (y - 1) % N or N
                    q, d = a * b, a ** kE * b ** n
                    Z = 0
                    for sigma in itertools.product(range(q), repeat=n):
                        Z += prod(1 + b * (sigma[u] == sigma[v]) for u, v in edges)
                    Z %= d * N
                    total += 1
                    bad += Z % d != 0 or Z // d != tutte(n, edges, x, y) % N
    return total, bad


# ------------------------------------------------------ thm:connectivity-mod
def check_connectivity_mod(trials=60):
    bad = total = 0
    for _ in range(trials):
        nv = random.randint(1, 4)
        edges = random_multigraph(nv, random.randint(0, 4))
        ne = len(edges)
        w = [[random.randint(-3, 3) for _bit in range(2)] for _ in range(nv + ne)]
        pair = random.sample(range(nv + ne), 2) if nv + ne >= 2 else None
        w2 = {yz: random.randint(-2, 2) for yz in itertools.product(range(2), repeat=2)}
        for N in (2, 3, 4, 6):
            if N == 6 and nv == 4:
                continue
            target = new = empty = 0
            for phi in itertools.product(range(2), repeat=nv + ne):
                weight = prod(w[i][phi[i]] for i in range(nv + ne))
                if pair:
                    weight *= w2[(phi[pair[0]], phi[pair[1]])]
                act = [v for v in range(nv) if phi[v]]
                live = [(u, v) for e, (u, v) in enumerate(edges)
                        if phi[nv + e] and phi[u] and phi[v]]
                if act:
                    index = {v: i for i, v in enumerate(act)}
                    comps = components(len(act), [(index[u], index[v]) for u, v in live])
                    if len(comps) == 1:
                        target += weight
                else:
                    empty += weight
                count = 0
                for sigma in itertools.product(range(1, N + 1), repeat=nv):
                    if any(not phi[v] and sigma[v] != 1 for v in range(nv)):
                        continue
                    if any(u != v and sigma[u] != sigma[v] for u, v in live):
                        continue
                    count += 1
                new += weight * count
            diff = (new - empty) % (N * N)
            total += 1
            bad += diff % N != 0 or diff // N != target % N
    return total, bad


# ----------------------------------------------------------------- eq:greene
def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    rank = 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] % p), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], -1, p)
        rows[rank] = [(v * inv) % p for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col] % p:
                f = rows[i][col]
                rows[i] = [(v - f * w) % p for v, w in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def rank_rational(rows):
    rows = [[Fraction(v) for v in r] for r in rows]
    rank = 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                f = rows[i][col] / rows[rank][col]
                rows[i] = [v - f * w for v, w in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def greene_instance(A, m, modulus, rank):
    """Returns the number of failures of the kernel count and of eq:greene."""
    rk = {}
    for F in subsets(range(m)):
        rk[F] = rank([[row[e] for e in F] for row in A]) if F else 0
    kernel = [xi for xi in itertools.product(range(modulus), repeat=m)
              if all(sum(r[e] * xi[e] for e in range(m)) % modulus == 0 for r in A)]
    bad = 0
    for F in subsets(range(m)):
        inside = sum(1 for xi in kernel if all(xi[e] == 0 for e in range(m) if e not in F))
        bad += inside != modulus ** (len(F) - rk[F])
    full = tuple(range(m))
    for bb in (Fraction(1), Fraction(2), Fraction(-3), Fraction(1, 2), Fraction(-modulus)):
        y1 = bb                       # y - 1
        x1 = Fraction(modulus) / bb   # x - 1
        T = sum(x1 ** (rk[full] - rk[F]) * y1 ** (len(F) - rk[F]) for F in subsets(range(m)))
        lhs = sum(y1 ** sum(1 for v in xi if v) * (y1 + modulus) ** sum(1 for v in xi if not v)
                  for xi in kernel)
        bad += lhs != Fraction(modulus) ** m / x1 ** rk[full] * T
    return bad


def check_greene(trials=40):
    bad = total = 0
    for _ in range(trials):
        for p in (2, 3, 5):
            m = random.randint(1, 5 if p < 5 else 4)
            rows = random.randint(1, 3)
            A = [[random.randrange(p) for _e in range(m)] for _r in range(rows)]
            total += 1
            bad += greene_instance(A, m, p, lambda M, p=p: rank_mod_p(M, p)) > 0
    return total, bad


def check_regular(trials=40):
    """cor:regular-tutte: totally unimodular matrices over Z/NZ, where the
    modulus N of the statement is the variable Q of this function."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(2, 4)
        m = random.randint(1, 5)
        if random.random() < 0.7:     # incidence matrix of an oriented multigraph
            arcs = random_multigraph(n, m, loops=False)
            A = [[(v == a[1]) - (v == a[0]) for a in arcs] for v in range(n)]
            if random.random() < 0.5:
                A = A[1:]
        else:                         # interval matrix: consecutive ones in every column
            A = [[0] * m for _ in range(n)]
            for e in range(m):
                lo = random.randrange(n)
                hi = random.randint(lo, n - 1)
                for i in range(lo, hi + 1):
                    A[i][e] = 1
        for Q in (2, 3, 4, 6):
            if Q == 6 and m == 5:
                continue
            total += 1
            bad += greene_instance(A, m, Q, rank_rational) > 0
    return total, bad


# ------------------------------------------- cor:induced-forests, cor:tree-degrees
def forest_elements(n, edges, t):
    """Vertex part and edge elements of thm:two-weights with b_e = c_e = 1."""
    psi = [gen(2 * v) for v in range(n)]
    bpsi = [gen(2 * v + 1) for v in range(n)]
    tau = [gmul(psi[v], bpsi[v]) for v in range(n)]
    vertex_part = gprod(gadd({0: 1}, gscale(tau[v], t)) for v in range(n))
    Q = [gadd(tau[u], tau[v],
              gscale(gmul(psi[u], bpsi[v]), -1),
              gscale(gmul(psi[v], bpsi[u]), -1),
              gscale(gmul(tau[u], tau[v]), -t)) for u, v in edges]
    return vertex_part, Q


def check_induced_forests(trials=80):
    """The sum in the proof of cor:induced-forests: the constrained sum of
    cor:pseudoforests equals sum_U t^{k(G[U]) + n - |U|} z^{|U|} over the
    vertex sets U that induce a forest."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(1, 5)
        m = random.randint(0, 6)
        edges = random_multigraph(n, m)
        t = random.randint(-3, 3)
        z = random.randint(-3, 3)
        vertex_part, Q = forest_elements(n, edges, t)
        lhs = rhs = 0
        for U in subsets(range(n)):
            inside = [e for e, (u, v) in enumerate(edges) if u in U and v in U]
            lhs += z ** len(U) * berezin(
                gmul(vertex_part, gprod(Q[e] for e in inside)), 2 * n)
            index = {v: i for i, v in enumerate(U)}
            k = len(components(len(U), [(index[edges[e][0]], index[edges[e][1]])
                                        for e in inside]))
            if len(inside) == len(U) - k:                    # G[U] is a forest
                rhs += t ** (k + n - len(U)) * z ** len(U)
        total += 1
        bad += lhs != rhs
    return total, bad


def check_tree_degrees(trials=80):
    """The sum in the proof of cor:tree-degrees: with a constraint of value
    rho_v(i) on the non-loop edges at v, i >= 1 of them selected, the sum of
    cor:pseudoforests equals sum_F t^{k(F)} prod_v rho_v(d_F(v)) over the
    forests F, where vertices of degree 0 contribute 1."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(2, 5)
        m = random.randint(1, 6)
        edges = random_multigraph(n, m)
        t = random.randint(-3, 3)
        rho = [[1] + [random.randint(-2, 2) for _ in range(m)] for _ in range(n)]
        vertex_part, Q = forest_elements(n, edges, t)
        lhs = rhs = 0
        for A in subsets(range(m)):
            deg = [0] * n
            for e in A:
                u, v = edges[e]
                if u != v:
                    deg[u] += 1
                    deg[v] += 1
            weight = prod(rho[v][deg[v]] for v in range(n))
            lhs += weight * berezin(gmul(vertex_part, gprod(Q[e] for e in A)), 2 * n)
            k = len(components(n, [edges[e] for e in A]))
            if len(A) == n - k:                              # A is a forest
                rhs += weight * t ** k
        total += 1
        bad += lhs != rhs
    return total, bad


def check_degree_counter(trials=400):
    """The counters in the proof of cor:connected-sets hold the number of
    selected neighbours, capped at 3."""
    bad = total = 0
    for _ in range(trials):
        bits = [random.randint(0, 1) for _ in range(random.randint(0, 8))]
        counter = 0
        for x in bits:
            counter = min(3, counter + x)
        total += 1
        bad += counter != min(3, sum(bits))
    return total, bad


# ------------------------------------------------------------------ cor:oct
def random_simple_graph(n, prob=0.5):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if random.random() < prob]


def is_bipartite(vertices, edges):
    colour = {}
    for start in vertices:
        if start in colour:
            continue
        colour[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for a, b in edges:
                if u in (a, b):
                    w = b if u == a else a
                    if w not in colour:
                        colour[w] = 1 - colour[u]
                        stack.append(w)
                    elif colour[w] == colour[u]:
                        return False
    return True


def induced_components(n, edges, selected):
    """Number of components of the subgraph induced by the vertices v with
    selected[v] != 0."""
    U = [v for v in range(n) if selected[v]]
    index = {v: i for i, v in enumerate(U)}
    inside = [(index[u], index[v]) for u, v in edges if u in index and v in index]
    return len(components(len(U), inside)) if U else 0


def check_oct(trials=60):
    """The component polynomial of the proof of cor:oct at y = 1/2: the
    variables x^0_v, x^1_v with the two clauses of every edge."""
    bad = total = 0
    half = Fraction(1, 2)
    for _ in range(trials):
        n = random.randint(1, 5)
        edges = random_simple_graph(n)
        for j in (1, 2, 3):
            lhs = Fraction(0)
            for x0 in itertools.product(range(2), repeat=n):
                for x1 in itertools.product(range(2), repeat=n):
                    if any(x0[v] and x1[v] for v in range(n)):
                        continue
                    if any((x0[u] and x0[v]) or (x1[u] and x1[v]) for u, v in edges):
                        continue
                    x = [x0[v] | x1[v] for v in range(n)]
                    lhs += Fraction(j) ** (n - sum(x)) * half ** induced_components(n, edges, x)
            rhs = 0
            for d in itertools.product(range(2), repeat=n):
                rest = [v for v in range(n) if not d[v]]
                live = [(u, v) for u, v in edges if not d[u] and not d[v]]
                if is_bipartite(rest, live):
                    rhs += j ** sum(d)
            total += 1
            bad += lhs != rhs
    return total, bad


# ----------------------------------------------------------- thm:components
def same_order(a, b):
    return all((a[i] < a[j]) == (b[i] < b[j]) for i in range(len(a)) for j in range(len(a)))


def order_invariant(domains, f):
    points = list(itertools.product(*domains))
    return all(f(*a) == f(*b) for a in points for b in points if same_order(a, b))


def partition_function(domain, constraints, comparisons):
    """Brute force. domain maps a variable to its list of values, a
    constraint is (scope, function), a comparison (u, v) demands u <= v."""
    names = list(domain)
    total = Fraction(0)
    for values in itertools.product(*(domain[x] for x in names)):
        a = dict(zip(names, values))
        if any(a[u] > a[v] for u, v in comparisons):
            continue
        w = Fraction(1)
        for scope, f in constraints:
            w *= f(*(a[x] for x in scope))
            if w == 0:
                break
        total += w
    return total


def check_components(trials=140):
    """Proof of thm:components: the instance I_q, built from items (i) to
    (v), has partition function P(q), and the constraints of (i), (ii) and
    (iv) are order-invariant. The padding variables are omitted."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(1, 3)
        q = random.randint(1, 3 if n < 3 else 2)
        edges = random_simple_graph(n, 0.6)
        N = n + random.randint(0, 1)       # the set X: variables 0..N-1; variable v belongs to vertex v
        tables = []
        for _ in range(random.randint(0, 3)):
            scope = tuple(random.sample(range(N), random.randint(1, min(2, N))))
            table = {a: random.randint(-2, 3) for a in itertools.product(range(2), repeat=len(scope))}
            tables.append((scope, table))
        clauses = [((random.randrange(N), random.randint(0, 1)), (random.randrange(N), random.randint(0, 1)))
                   for _ in range(random.randint(0, 3))]       # literal (variable, sign), sign 1 = positive
        direct = Fraction(0)
        for phi in itertools.product(range(2), repeat=N):
            if any(phi[x] != s and phi[y] != t for (x, s), (y, t) in clauses):
                continue
            w = Fraction(1)
            for scope, table in tables:
                w *= table[tuple(phi[x] for x in scope)]
            direct += w * q ** induced_components(n, edges, phi[:n])
        domain = {("x", i): [0, 1] for i in range(N)}
        domain.update({("not x", i): [0, 1] for i in range(N)})
        domain["bot"] = [0]
        domain["top"] = [q + 1]
        for v in range(n):
            domain[("low", v)] = list(range(0, q + 1))
            domain[("high", v)] = list(range(1, q + 2))
        constraints, comparisons = [], []
        ok = True
        for scope, table in tables:                                    # (i)
            f = (lambda table: lambda *vals: table[tuple(int(x > vals[-1]) for x in vals[:-1])])(table)
            sc = tuple(("x", i) for i in scope) + ("bot",)
            constraints.append((sc, f))
            ok &= order_invariant([domain[x] for x in sc], f)
        for i in range(N):                                             # (ii)
            f = lambda x, y: int(x != y)
            constraints.append(((("x", i), ("not x", i)), f))
            ok &= order_invariant([[0, 1], [0, 1]], f)
        variable = lambda x, sign: ("x", x) if sign else ("not x", x)
        for (x, s), (y, t) in clauses:                                 # (iii)
            comparisons.append((variable(x, 1 - s), variable(y, t)))
        for v in range(n):                                             # (iv)
            def f(x, bot, top, low, high):
                if x == bot:
                    return int(low == bot and high == top)
                return int(low == high)
            sc = (("x", v), "bot", "top", ("low", v), ("high", v))
            constraints.append((sc, f))
            ok &= order_invariant([domain[x] for x in sc], f)
        for u, v in edges:                                             # (v)
            comparisons.append((("low", u), ("high", v)))
            comparisons.append((("low", v), ("high", u)))
        total += 1
        bad += (not ok) or partition_function(domain, constraints, comparisons) != direct
    return total, bad


def check_selected_edges(trials=300):
    """Proof of cor:components-csp: on V and the selected edges, the graph
    G' induces as many components as the spanning subgraph has."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(1, 5)
        edges = random_multigraph(n, random.randint(0, 7))
        m = len(edges)
        sub = []
        for i, (u, v) in enumerate(edges):
            sub.append((u, n + i))
            if v != u:
                sub.append((v, n + i))
        for mask in range(2 ** m):
            A = [edges[i] for i in range(m) if mask >> i & 1]
            selected = [1] * n + [mask >> i & 1 for i in range(m)]
            total += 1
            bad += induced_components(n + m, sub, selected) != len(components(n, A))
    return total, bad


def check_connected_sets(trials=60):
    """Proof of cor:connected-sets (i): the signed variables x'_v with their
    clauses select the dominating sets, and the clauses of the edges the
    vertex covers."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(1, 5)
        edges = random_simple_graph(n)
        closed = [{v} | {u for e in edges for u in e if v in e} for v in range(n)]
        for x in itertools.product(range(2), repeat=n):
            U = {v for v in range(n) if x[v]}
            signed = 0
            for xp in itertools.product(range(2), repeat=n):
                if any(xp[v] and x[u] for v in range(n) for u in closed[v]):
                    continue
                signed += (-1) ** sum(xp)
            total += 1
            bad += signed != int(all(closed[v] & U for v in range(n)))
    return total, bad


# ------------------------------------------------- cor:connected-partitions
def connected_on(vertices, edges):
    vertices = list(vertices)
    if not vertices:
        return False
    index = {v: i for i, v in enumerate(vertices)}
    inside = [(index[u], index[v]) for u, v in edges if u in index and v in index]
    return len(components(len(vertices), inside)) == 1


def check_partitions(trials=60):
    """Proof of cor:connected-partitions: with nonempty parts, the copies of
    G have r induced components exactly if every part is connected."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(2, 5)
        r = random.randint(2, 3)
        edges = random_simple_graph(n, 0.6)
        copies = [(u + i * n, v + i * n) for i in range(r) for u, v in edges]
        for p in itertools.product(range(r), repeat=n):
            if len(set(p)) < r:
                continue
            selected = [int(p[v] == i) for i in range(r) for v in range(n)]
            parts = [[v for v in range(n) if p[v] == i] for i in range(r)]
            total += 1
            bad += (induced_components(r * n, copies, selected) == r) != all(
                connected_on(part, edges) for part in parts)
    return total, bad


def check_bonds(trials=60):
    """An edge cut of a connected graph is minimal exactly if both sides
    induce connected subgraphs (the remark after cor:connected-partitions)."""
    bad = total = 0
    for _ in range(trials):
        n = random.randint(2, 6)
        edges = random_simple_graph(n, 0.6)
        if len(components(n, edges)) != 1:
            continue
        for mask in range(1, 2 ** n - 1):
            U = [v for v in range(n) if mask >> v & 1]
            W = [v for v in range(n) if not mask >> v & 1]
            cut = [e for e in edges if (e[0] in U) != (e[1] in U)]
            minimal = all(
                len(components(n, [f for f in edges if f not in cut or f == e])) == 1
                for e in cut)
            total += 1
            bad += minimal != (connected_on(U, edges) and connected_on(W, edges))
    return total, bad


CHECKS = [
    ("thm:grassmann", check_grassmann),
    ("thm:two-weights", check_two_weights),
    ("prop:cycle-weights", check_cycle_weights),
    ("prop:bases", check_bases),
    ("thm:modular", check_modular),
    ("thm:connectivity-mod", check_connectivity_mod),
    ("eq:greene, thm:sparse-matroid", check_greene),
    ("cor:regular-tutte", check_regular),
    ("cor:induced-forests", check_induced_forests),
    ("cor:tree-degrees", check_tree_degrees),
    ("thm:components", check_components),
    ("cor:components-csp", check_selected_edges),
    ("cor:connected-sets (dominating sets)", check_connected_sets),
    ("cor:connected-sets (degree counter)", check_degree_counter),
    ("cor:oct", check_oct),
    ("cor:connected-partitions (copies)", check_partitions),
    ("cor:connected-partitions (bonds)", check_bonds),
]

if __name__ == "__main__":
    failures = 0
    for name, check in CHECKS:
        total, bad = check()
        failures += bad
        print(f"{name}: {total} cases, {bad} failures", flush=True)
    sys.exit(1 if failures else 0)
