"""Exhaustive checks on small instances.

Checked statements (LaTeX labels of main.tex), for a number t of graphs that
is not fixed:
  thm:components   the instance I_q of the proof, built literally for
                   t graphs (variables x, xbar, bot, top_i, sigma^{i-}_v,
                   sigma^{i+}_v with their domains; constraints (i)-(v)),
                   with shared variables between graphs and graphs without
                   vertices deleted first; its partition function equals
                   P_I(q_1,...,q_t), and every coefficient of P_I is
                   sum_q prod_i Linv_i[k_i][q_i] * Z(I_q) over the product
                   grid prod_i [n_i+1] (one coefficient at a time, as in
                   the proof), compared with the direct definition.
  thm:directed (i) the instance of the proof (I_q plus alpha_v, beta_v,
                   top_H, the signed vertex constraints and the strict arc
                   comparisons) for t = 1, 2, 3 graphs and a directed graph
                   H with loops; interpolation on the grid
                   prod_i [n_i+1] x {0,...,n_H} and evaluation at q = -1,
                   compared with the sum over the assignments for which
                   D_phi has no directed cycle.

The partition functions are evaluated by exhaustive search over the colour
variables of each graph separately, given the variables of I (the
constraints of different graphs share only variables of I, so this is the
partition function itself, regrouped).

  cor:steiner-cost-values  the reduction of the proof for empty classes:
                   with r <= 6 classes, some empty, the count
                   N(s,h,a_1,...,a_r) is 0 unless a_i = a_{i-1} (a_0 = s)
                   for every empty E_i, and then equals the count for the
                   partition without the empty classes; brute force over
                   all vertex sets.

Mutations (each must be detected): 'grid' interpolates on [n_i] instead of
[n_i+1] in one coordinate; 'edges' drops the second comparison of every edge
of the last graph; 'loop' omits the comparison of loops of H.
Usage: python3 -I checks/many_graphs.py
"""
import itertools
import random
import sys
from fractions import Fraction

rng = random.Random(20261228)


# ---------------------------------------------------------------- helpers
def components(U, edges):
    parent = {v: v for v in U}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in edges:
        if u in parent and v in parent:
            parent[find(u)] = find(v)
    return len({find(v) for v in U})


def inverse_vandermonde(nodes):
    """Matrix M with coeff_k = sum_j M[k][j] * f(nodes[j]) for deg f < len."""
    d = len(nodes)
    A = [[Fraction(x) ** k for k in range(d)] for x in nodes]  # f(x_j)=sum_k A[j][k] c_k
    # invert A by Gauss-Jordan
    M = [row[:] + [Fraction(int(i == j)) for j in range(d)] for i, row in enumerate(A)]
    for c in range(d):
        p = next(r for r in range(c, d) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(d):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [row[d:] for row in M]  # (A^{-1})[k][j]


def lagrange_at(nodes, x0):
    """Weights w_j with f(x0) = sum_j w_j f(nodes[j]) for deg f < len."""
    w = []
    for j, xj in enumerate(nodes):
        num = Fraction(1)
        for i, xi in enumerate(nodes):
            if i != j:
                num *= Fraction(x0 - xi, xj - xi)
        w.append(num)
    return w


def has_cycle(U, arcs):
    U = set(U)
    A = [(u, v) for u, v in arcs if u in U and v in U]
    if any(u == v for u, v in A):
        return True
    indeg = {v: 0 for v in U}
    for u, v in A:
        indeg[v] += 1
    stack = [v for v in U if indeg[v] == 0]
    seen = 0
    while stack:
        u = stack.pop()
        seen += 1
        for a, b in A:
            if a == u:
                indeg[b] -= 1
                if indeg[b] == 0:
                    stack.append(b)
    return seen < len(U)


# ---------------------------------------------------------------- instances
def random_instance(nx, B=2, nclauses=2, nfurther=2):
    X = list(range(nx))
    clauses = []
    for _ in range(nclauses):
        a, b = rng.sample(X, 2) if nx >= 2 else (0, 0)
        clauses.append(((a, rng.random() < 0.5), (b, rng.random() < 0.5)))
    further = []
    for _ in range(nfurther):
        scope = rng.sample(X, min(B, nx))
        table = {a: Fraction(rng.choice([0, 1, 2, -1, 3]), rng.choice([1, 2]))
                 for a in itertools.product((0, 1), repeat=len(scope))}
        further.append((scope, table))
    return X, clauses, further


def random_graph(nv, xvars):
    V = list(range(nv))
    E = [(u, v) for u, v in itertools.combinations(V, 2) if rng.random() < 0.6]
    var = {v: rng.choice(xvars) for v in V}   # variables may be shared
    return V, E, var


def wt(phi, clauses, further):
    for (a, sa), (b, sb) in clauses:
        la = phi[a] if sa else 1 - phi[a]
        lb = phi[b] if sb else 1 - phi[b]
        if not (la or lb):
            return Fraction(0)
    w = Fraction(1)
    for scope, table in further:
        w *= table[tuple(phi[x] for x in scope)]
    return w


def literal_clause_part(phi, clauses, nx):
    """Constraints (ii) and (iii), summed over the variables xbar literally."""
    total = 0
    for xbar in itertools.product((0, 1), repeat=nx):
        ok = all(phi[x] != xbar[x] for x in range(nx))
        for (a, sa), (b, sb) in clauses:
            first = xbar[a] if sa else phi[a]     # variable of the negation of the first literal
            second = phi[b] if sb else xbar[b]    # variable of the second literal
            ok = ok and first <= second
        total += ok
    return total


def graph_factor(phi, graph, q, drop_second=False):
    """Sum over sigma^{i-}, sigma^{i+} of constraints (iv) and (v) of one graph."""
    V, E, var = graph
    bot, top = 0, q + 1
    total = 0
    doms = []
    for v in V:
        doms.append(range(0, q + 1))
        doms.append(range(1, q + 2))
    for s in itertools.product(*doms):
        sm = {v: s[2 * i] for i, v in enumerate(V)}
        sp = {v: s[2 * i + 1] for i, v in enumerate(V)}
        ok = True
        for v in V:
            x = phi[var[v]]
            if x == bot:
                ok = ok and sm[v] == bot and sp[v] == top
            else:
                ok = ok and sm[v] == sp[v]
            if not ok:
                break
        if not ok:
            continue
        for u, v in E:
            ok = ok and sm[u] <= sp[v]
            if not drop_second:
                ok = ok and sm[v] <= sp[u]
        total += ok
    return total


def H_factor(phi, H, q, mutate=None):
    """Sum over alpha_v, beta_v of the vertex constraints and arc comparisons of (i)."""
    VH, arcs, var = H
    total = Fraction(0)
    doms = []
    for v in VH:
        doms.append(range(1, q + 2))
        doms.append(range(0, q + 1))
    for s in itertools.product(*doms):
        al = {v: s[2 * i] for i, v in enumerate(VH)}
        be = {v: s[2 * i + 1] for i, v in enumerate(VH)}
        val = Fraction(1)
        for v in VH:
            if phi[var[v]] == 1 and al[v] == be[v]:
                val *= -1
            elif phi[var[v]] == 0 and al[v] == q + 1 and be[v] == 0:
                pass
            else:
                val = 0
                break
        if val == 0:
            continue
        for u, v in arcs:
            if mutate == 'loop' and u == v:
                continue
            if not be[u] < al[v]:
                val = 0
                break
        total += val
    return total


# ---------------------------------------------------------------- checks
def check_components(nx, graphs, clauses, further, mutate=None):
    graphs = [g for g in graphs if g[0]]          # graphs without vertices deleted
    t = len(graphs)
    sizes = [len(g[0]) for g in graphs]
    # direct polynomial: dict exponent tuple -> coefficient
    direct = {}
    for phi in itertools.product((0, 1), repeat=nx):
        w = wt(phi, clauses, further)
        if w == 0:
            continue
        k = tuple(components([v for v in g[0] if phi[g[2][v]] == 1], g[1]) for g in graphs)
        direct[k] = direct.get(k, 0) + w
    # literal values on the grid
    grids = [list(range(1, n + 2)) for n in sizes]
    if mutate == 'grid' and t:
        grids[0] = grids[0][:-1]
    Z = {}
    for qs in itertools.product(*grids):
        val = Fraction(0)
        for phi in itertools.product((0, 1), repeat=nx):
            c = literal_clause_part(phi, clauses, nx)
            if c == 0:
                continue
            w = Fraction(1)
            for scope, table in further:
                w *= table[tuple(phi[x] for x in scope)]
            if w == 0:
                continue
            for i, g in enumerate(graphs):
                w *= graph_factor(phi, g, qs[i],
                                  drop_second=(mutate == 'edges' and i == t - 1))
                if w == 0:
                    break
            val += c * w
        Z[qs] = val
        # Z(I_q) = P_I(q)
        if mutate is None:
            P = sum(coef * prod_pow(qs, k) for k, coef in direct.items())
            if P != val:
                return False
    Minv = [inverse_vandermonde(g) for g in grids]
    for k in itertools.product(*[range(len(g)) for g in grids]):
        coef = Fraction(0)
        for idx in itertools.product(*[range(len(g)) for g in grids]):
            w = Fraction(1)
            for i in range(t):
                w *= Minv[i][k[i]][idx[i]]
            coef += w * Z[tuple(grids[i][idx[i]] for i in range(t))]
        if coef != direct.get(k, 0):
            return False
    for k in direct:
        if any(k[i] >= len(grids[i]) for i in range(t)) and direct[k] != 0:
            return False
    return True


def prod_pow(qs, k):
    r = 1
    for q, e in zip(qs, k):
        r *= q ** e
    return r


def check_directed(nx, graphs, H, clauses, further, mutate=None):
    graphs = [g for g in graphs if g[0]]
    t = len(graphs)
    sizes = [len(g[0]) for g in graphs]
    VH, arcs, hvar = H
    nH = len(VH)
    direct = {}
    for phi in itertools.product((0, 1), repeat=nx):
        w = wt(phi, clauses, further)
        if w == 0:
            continue
        U = [v for v in VH if phi[hvar[v]] == 1]
        if has_cycle(U, arcs):
            continue
        k = tuple(components([v for v in g[0] if phi[g[2][v]] == 1], g[1]) for g in graphs)
        direct[k] = direct.get(k, 0) + w
    grids = [list(range(1, n + 2)) for n in sizes]
    qgrid = list(range(0, nH + 1))
    Z = {}
    for qs in itertools.product(*grids):
        for q in qgrid:
            val = Fraction(0)
            for phi in itertools.product((0, 1), repeat=nx):
                c = literal_clause_part(phi, clauses, nx)
                if c == 0:
                    continue
                w = Fraction(1)
                for scope, table in further:
                    w *= table[tuple(phi[x] for x in scope)]
                for i, g in enumerate(graphs):
                    if w == 0:
                        break
                    w *= graph_factor(phi, g, qs[i])
                if w == 0:
                    continue
                w *= H_factor(phi, H, q, mutate)
                val += c * w
            Z[qs + (q,)] = val
    Minv = [inverse_vandermonde(g) for g in grids]
    lw = lagrange_at(qgrid, -1)
    for k in itertools.product(*[range(len(g)) for g in grids]):
        coef = Fraction(0)
        for idx in itertools.product(*[range(len(g)) for g in grids]):
            w = Fraction(1)
            for i in range(t):
                w *= Minv[i][k[i]][idx[i]]
            qs = tuple(grids[i][idx[i]] for i in range(t))
            coef += w * sum(lw[j] * Z[qs + (qgrid[j],)] for j in range(len(qgrid)))
        if coef != direct.get(k, 0):
            return False
    return True


def steiner_counts(n, classes, kappa):
    N = {}
    for mask in range(1, 1 << n):
        U = [v for v in range(n) if mask >> v & 1]
        cum, ks = [], []
        for Ei in classes:
            cum = cum + Ei
            ks.append(components(U, cum))
        key = (len(U), sum(kappa[v] for v in U)) + tuple(ks)
        N[key] = N.get(key, 0) + 1
    return N


def check_empty_classes(n, classes, kappa):
    full = steiner_counts(n, classes, kappa)
    keep = [i for i, Ei in enumerate(classes) if Ei]
    red = steiner_counts(n, [classes[i] for i in keep], kappa)
    r = len(classes)
    for s_ in range(1, n + 1):
        for h in range(0, sum(kappa) + 1):
            for a in itertools.product(range(1, n + 1), repeat=r):
                ok = all(a[i] == (a[i - 1] if i else s_) for i in range(r) if not classes[i])
                want = red.get((s_, h) + tuple(a[i] for i in keep), 0) if ok else 0
                if full.get((s_, h) + a, 0) != want:
                    return False
    return True


def main():
    results = {}

    def run(name, f, cases, expect=True):
        fails = sum(1 for args in cases if f(*args) != expect)
        results[name] = (len(cases), fails)
        word = 'failures' if expect else 'undetected'
        print(f'{name}: {len(cases)} cases, {fails} {word}')

    comp_cases = []
    for _ in range(60):
        nx = rng.randint(2, 4)
        X, clauses, further = random_instance(nx)
        t = rng.randint(1, 4)
        graphs = [random_graph(rng.choice([0, 1, 2, 2, 3]) if t > 1 else rng.randint(1, 3), X)
                  for _ in range(t)]
        comp_cases.append((nx, graphs, clauses, further))
    run('thm:components, t <= 4 graphs (shared variables, empty graphs)', check_components,
        comp_cases)

    dir_cases = []
    for _ in range(30):
        nx = rng.randint(2, 3)
        X, clauses, further = random_instance(nx, nclauses=1, nfurther=1)
        t = rng.randint(1, 3)
        graphs = [random_graph(rng.randint(1, 2), X) for _ in range(t)]
        nH = rng.randint(1, 3)
        VH = list(range(nH))
        arcs = [(u, v) for u in VH for v in VH if rng.random() < 0.45]
        H = (VH, arcs, {v: rng.choice(X) for v in VH})
        dir_cases.append((nx, graphs, H, clauses, further))
    run('thm:directed (i), t <= 3 graphs and H with loops', check_directed, dir_cases)

    st_cases = []
    for _ in range(40):
        n = rng.randint(2, 4)
        r = rng.randint(2, 6)
        E = [(u, v) for u, v in itertools.combinations(range(n), 2) if rng.random() < 0.7]
        classes = [[] for _ in range(r)]
        for e in E:
            classes[rng.randrange(r)].append(e)
        st_cases.append((n, classes, [rng.randint(0, 2) for _ in range(n)]))
    run('cor:steiner-cost-values, empty classes, r <= 6', check_empty_classes, st_cases)

    # mutations: a mutation is detected if some case fails
    for name, mut, f, cases in [
            ('mutation grid', 'grid', check_components, comp_cases[:20]),
            ('mutation edges', 'edges', check_components,
             [c for c in comp_cases if any(len(g[1]) for g in c[1] if g[0])][:20]),
            ('mutation loop', 'loop', check_directed,
             [c for c in dir_cases if any(u == v for u, v in c[2][1])][:15])]:
        fails = sum(1 for args in cases if not f(*args, mutate=mut))
        print(f'{name}: {len(cases)} cases, detected on {fails}')
        results[name] = (len(cases), 0 if fails else 1)
    ok = all(v[1] == 0 for v in results.values())
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
