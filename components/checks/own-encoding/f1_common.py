"""Shared helpers for the F1 checks of sec:own-encoding (main.tex) (Part F).

Builds random instances I_0 as in the hypotheses of enc:uses (small sizes),
the normal form I_1 of enc:def-normal, keys, items, the copy graph Gamma of
enc:def-copy-fixed, priorities and Kruskal trees of enc:def-kruskal.
Everything is brute force; nothing here is clever on purpose.
"""
import itertools
import random


def clog2(n):
    """ceil(log2 n) for n >= 1."""
    return (n - 1).bit_length()


# ---------------------------------------------------------------- instances
def order_type(vals):
    """Order type of a tuple of integers: the tuple of dense ranks."""
    s = sorted(set(vals))
    return tuple(s.index(v) for v in vals)


class Instance:
    """Ring CSP instance over Q with integer domains (intervals).

    doms[v] = (lo, hi); cons = list of (kind, scope, data) with kind in
    'le', 'lt' (comparison scope[0] <= / < scope[1]), 'eq' (equality),
    'oi' (order-invariant 0/1 function: data = dict order type -> bit).
    """

    def __init__(self, doms, cons, U):
        self.doms, self.cons, self.U = list(doms), list(cons), list(U)

    def value(self, c, a):
        kind, sc, data = c
        if kind == 'le':
            return int(a[sc[0]] <= a[sc[1]])
        if kind == 'lt':
            return int(a[sc[0]] < a[sc[1]])
        if kind == 'eq':
            return int(a[sc[0]] == a[sc[1]])
        return data.get(order_type([a[x] for x in sc]), 0)

    def assignments(self):
        rng = [range(lo, hi + 1) for lo, hi in self.doms]
        for t in itertools.product(*rng):
            yield t

    def ZA(self, A):
        tot = 0
        for a in self.assignments():
            p = 1
            for c in self.cons:
                if not self.value(c, a):
                    p = 0
                    break
            if p:
                tot += A[tuple(a[u] for u in self.U)]
        return tot


def random_instance(rnd, n0max=5, dommax=4, maxval=5, B=3):
    n0 = rnd.randint(1, n0max)
    doms = []
    for _ in range(n0):
        if rnd.random() < 0.3:
            doms.append((0, 1))
        else:
            lo = rnd.randint(0, maxval - 1)
            hi = min(maxval, lo + rnd.randint(0, dommax - 1))
            doms.append((lo, hi))
    cons = []
    for _ in range(rnd.randint(0, 2 * n0)):
        x, y = rnd.randrange(n0), rnd.randrange(n0)
        if x == y:
            continue
        cons.append((rnd.choice(['le', 'le', 'lt']), (x, y), None))
    for _ in range(rnd.randint(0, 2)):
        k = rnd.randint(1, min(B, n0))
        sc = tuple(rnd.sample(range(n0), k))
        data = {}
        for t in itertools.product(range(k), repeat=k):
            if t == order_type(t):
                data[t] = int(rnd.random() < 0.7)
        cons.append(('oi', sc, data))
    if rnd.random() < 0.4 and n0 >= 2:
        x, y = rnd.sample(range(n0), 2)
        cons.append(('eq', (x, y), None))
    U = [v for v in range(n0) if doms[v] == (0, 1) and rnd.random() < 0.7]
    return Instance(doms, cons, U)


def random_A(rnd, U, mu=3):
    return {a: rnd.randrange(1 << mu) for a in itertools.product((0, 1), repeat=len(U))}


# -------------------------------------------------------------- normal form
def sccs(n, arcs):
    reach = [[i == j for j in range(n)] for i in range(n)]
    for x, y in arcs:
        reach[x][y] = True
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    if reach[k][j]:
                        reach[i][j] = True
    comp = [None] * n
    comps = []
    for i in range(n):
        if comp[i] is None:
            X = [j for j in range(n) if reach[i][j] and reach[j][i]]
            for j in X:
                comp[j] = len(comps)
            comps.append(X)
    return comp, comps


def topo(nodes, arcs):
    nodes = list(nodes)
    indeg = {v: 0 for v in nodes}
    for x, y in arcs:
        indeg[y] += 1
    out = []
    ready = sorted(v for v in nodes if indeg[v] == 0)
    while ready:
        v = ready.pop(0)
        out.append(v)
        for x, y in arcs:
            if x == v:
                indeg[y] -= 1
                if indeg[y] == 0:
                    ready.append(y)
                    ready.sort()
    assert len(out) == len(nodes), "cycle"
    return out


class NormalForm:
    """I_1 of enc:def-normal.  Tasks: 0..n0-1 original, n0 = bot,
    n0+1+v = copy of v.  mutate in {None, 'no-reverse'}: the mutation ranks
    the copies along a topological order of the strict arcs, not its reverse."""

    def __init__(self, I0, C=None, mutate=None):
        n0 = len(I0.doms)
        self.n0 = n0
        self.zero = False
        cmp_arcs = [(c[1][0], c[1][1]) for c in I0.cons if c[0] in ('le', 'lt')]
        comp, comps = sccs(n0, cmp_arcs)
        for c in I0.cons:
            if c[0] == 'lt' and comp[c[1][0]] == comp[c[1][1]]:
                self.zero = True
        self.bot = n0
        cp = lambda v: n0 + 1 + v
        self.doms = list(I0.doms) + [(0, 0)] + list(I0.doms)
        cons = []
        for c in I0.cons:
            if c[0] in ('le', 'lt'):
                x, y = c[1]
                if comp[x] == comp[y]:
                    continue
                if c[0] == 'le':
                    cons.append(c)
                else:
                    cons.append(('lt', (cp(x), cp(y)), None))
            else:
                cons.append(c)
        for X in comps:
            for i in range(len(X) - 1):
                cons.append(('eq', (X[i], X[i + 1]), None))
        for v in range(n0):
            cons.append(('eq', (v, cp(v)), None))
        self.I1 = Instance(self.doms, cons, I0.U)
        self.n = 2 * n0 + 1
        # tie rank
        Dval = clog2(max(hi for lo, hi in self.doms) + 1) if C is None else clog2(n0 ** C + 1)
        self.Dval = max(Dval, 1)
        self.Dio = clog2(2 * n0 + 2)
        self.D = self.Dval + self.Dio
        self.iota = [None] * self.n
        if self.zero:
            return
        w_arcs = [c[1] for c in cons if c[0] == 'le']
        s_arcs = [c[1] for c in cons if c[0] == 'lt']
        for r, v in enumerate(topo(range(n0), w_arcs)):
            self.iota[v] = r
        self.iota[n0] = n0
        order = topo(range(n0 + 1, 2 * n0 + 1), s_arcs)
        if mutate != 'no-reverse':
            order = order[::-1]
        for r, v in enumerate(order):
            self.iota[v] = n0 + 1 + r
        self.arcs = [c[1] for c in cons if c[0] in ('le', 'lt')]
        self.cmps = [c for c in cons if c[0] in ('le', 'lt')]
        self.further = [c for c in cons if c[0] not in ('le', 'lt')]
        tp = []
        for ci, c in enumerate(self.further):
            sc = c[1]
            for x, y in itertools.combinations(sc, 2):
                if x == y:
                    continue
                if self.iota[x] > self.iota[y]:
                    x, y = y, x
                tp.append((x, y, ci))
        for u in I0.U:
            tp.append((self.bot, u, None))
        self.tests = tp

    def key(self, v, val):
        return val * (1 << self.Dio) + self.iota[v]

    def bits(self, k):
        """digits 1..D from the most significant, as a list (index 0 = digit 1)."""
        return [(k >> (self.D - j)) & 1 for j in range(1, self.D + 1)]


# ------------------------------------------------------------- copy graph
class Structure:
    """The data of enc:def-copy-fixed read from a normal form (or a tiny
    synthetic one): tasks 0..n-1, doms, iota, Dval, Dio, D, arcs, tests
    (x, x', constraint index or None), further constraints, bot, U."""

    def __init__(self, n, doms, iota, Dval, Dio, arcs, tests, further, bot, U):
        self.n, self.doms, self.iota = n, doms, iota
        self.Dval, self.Dio, self.D = Dval, Dio, Dval + Dio
        self.arcs, self.tests, self.further = arcs, tests, further
        self.bot, self.U = bot, U
        self.items = [(x, y, 'arc', None) for x, y in arcs] + \
                     [(x, y, 'test', ci) for x, y, ci in tests]
        # copy graph
        nv = n
        ports = {v: [] for v in range(n)}
        self.port = []                      # item index -> (port at x, port at x')
        for i, (x, y, _, _) in enumerate(self.items):
            px, py = nv, nv + 1
            nv += 2
            ports[x].append(px)
            ports[y].append(py)
            self.port.append((px, py))
        self.task_of = list(range(n)) + [None] * (nv - n)
        for v in range(n):
            for p in ports[v]:
                self.task_of[p] = v
        self.nv = nv
        edges = []                          # (u, v, kind, item)
        for v in range(n):
            path = [v] + ports[v]
            for a, b in zip(path, path[1:]):
                edges.append((a, b, 'copy', None))
        for i, (px, py) in enumerate(self.port):
            edges.append((px, py, 'item', i))
        for v in range(n - 1):
            edges.append((v, v + 1, 'dummy', None))
        self.edges = edges
        self.M1 = len(edges)
        self.copy_idx = [k for k, e in enumerate(edges) if e[2] == 'copy']

    @classmethod
    def from_normal_form(cls, nf):
        return cls(nf.n, nf.doms, nf.iota, nf.Dval, nf.Dio, nf.arcs,
                   nf.tests, nf.further, nf.bot, nf.I1.U)

    # keys
    def key(self, v, val):
        return val * (1 << self.Dio) + self.iota[v]

    def bit(self, k, j):
        return (k >> (self.D - j)) & 1

    def alpha(self, v):
        return self.key(v, self.doms[v][0])

    def omega(self, v):
        return self.key(v, self.doms[v][1])

    def first_diff(self, k1, k2):
        for j in range(1, self.D + 1):
            if self.bit(k1, j) != self.bit(k2, j):
                return j
        return 'eq'

    # fields: f = (tuple of (j, b) per item, tuple of (bm, bp) per task)
    def allowed_bounds(self, v, check_allowed=True):
        out = []
        cands = ['eq'] + list(range(1, self.D + 1))
        for bm in cands:
            if check_allowed and bm != 'eq' and self.bit(self.alpha(v), bm) != 0:
                continue
            for bp in cands:
                if check_allowed and bp != 'eq' and self.bit(self.omega(v), bp) != 1:
                    continue
                out.append((bm, bp))
        return out

    def item_choices(self, i):
        x, y, kind, _ = self.items[i]
        bs = (0,) if kind == 'arc' else (0, 1)
        return [(j, b) for j in range(1, self.D + 1) for b in bs]

    def all_fields(self, check_allowed=True):
        it = [self.item_choices(i) for i in range(len(self.items))]
        bd = [self.allowed_bounds(v, check_allowed) for v in range(self.n)]
        for a in itertools.product(*it):
            for b in itertools.product(*bd):
                yield (a, b)

    def weight(self, f, k):
        u, v, kind, i = self.edges[k]
        if kind == 'copy':
            return self.D + 1
        if kind == 'dummy':
            return 0
        return f[0][i][0]

    def prio(self, f, k):
        return (self.weight(f, k), k)

    def pins(self, f, omit_tie=False):
        P = [[] for _ in range(self.nv)]
        for i, (j, b) in enumerate(f[0]):
            px, py = self.port[i]
            P[px].append((j, b))
            P[py].append((j, 1 - b))
        for v in range(self.n):
            bm, bp = f[1][v]
            al, om = self.alpha(v), self.omega(v)
            lim = self.D + 1 if bm == 'eq' else bm
            for i in range(1, lim):
                P[v].append((i, self.bit(al, i)))
            if bm != 'eq':
                P[v].append((bm, 1))
            lim = self.D + 1 if bp == 'eq' else bp
            for i in range(1, lim):
                P[v].append((i, self.bit(om, i)))
            if bp != 'eq':
                P[v].append((bp, 0))
            if not omit_tie:
                for i in range(self.Dval + 1, self.D + 1):
                    P[v].append((i, self.bit(self.iota[v], i)))
        return P

    def kruskal(self, f):
        order = sorted(range(self.M1), key=lambda k: self.prio(f, k), reverse=True)
        uf = UF(self.nv)
        T = []
        for k in order:
            u, v, _, _ = self.edges[k]
            if uf.union(u, v):
                T.append(k)
        return frozenset(T)

    def spanning_trees(self):
        """All spanning trees containing the copy edges (as edge-index sets)."""
        others = [k for k in range(self.M1) if k not in self.copy_idx]
        need = self.nv - 1 - len(self.copy_idx)
        for S in itertools.combinations(others, need):
            uf = UF(self.nv)
            ok = True
            for k in list(self.copy_idx) + list(S):
                u, v, _, _ = self.edges[k]
                if not uf.union(u, v):
                    ok = False
                    break
            if ok:
                yield frozenset(self.copy_idx) | frozenset(S)

    def comps(self, edge_set):
        uf = UF(self.nv)
        for k in edge_set:
            u, v, _, _ = self.edges[k]
            uf.union(u, v)
        return [uf.find(x) for x in range(self.nv)]

    def pin_consistent_and_F(self, f, T, omit_tie=False):
        P = self.pins(f, omit_tie)
        F = 0
        for j in range(1, self.D + 1):
            cid = self.comps([k for k in T if self.weight(f, k) > j])
            seen = {}
            for x in range(self.nv):
                for (jj, b) in P[x]:
                    if jj == j:
                        if seen.setdefault(cid[x], b) != b:
                            return False, None
            F += len(set(cid)) - len(seen)
        return True, F

    def tree_tests(self, f, T, naming='least'):
        """All tree tests of the non-tree edges of T, with the naming
        'least vertex of the component of T^{>e}' (or a broken naming)."""
        for e in range(self.M1):
            if e in T:
                continue
            pe = self.prio(f, e)
            above = [k for k in T if self.prio(f, k) > pe]
            cid = self.comps(above)
            if naming == 'least':
                name = {}
                for x in range(self.nv):
                    name.setdefault(cid[x], x)
                nu = lambda x: name[cid[x]]
            else:                       # broken: not injective
                nu = lambda x: 0
            u, v, _, _ = self.edges[e]
            if nu(u) != nu(v):
                return False
        return True

    # relations, varpi, a_U
    def relation(self, jb):
        j, b = jb
        if j > self.Dval:
            return '='
        return '<' if b == 0 else '>'

    def aU(self, f):
        out = []
        for u in self.U:
            i = next(i for i, it in enumerate(self.items)
                     if it[2] == 'test' and it[3] is None and it[0] == self.bot and it[1] == u)
            out.append(1 if self.relation(f[0][i]) == '<' else 0)
        return tuple(out)

    def varpi(self, f, value_fn):
        """value_fn(c, assignment dict) -> 0/1; c ranges over further."""
        tot = 1
        for ci, c in enumerate(self.further):
            sc = c[1]
            rel = {}
            for i, it in enumerate(self.items):
                if it[2] == 'test' and it[3] == ci:
                    rel[(it[0], it[1])] = self.relation(f[0][i])
            val = 0
            rngs = [range(self.doms[x][0], self.doms[x][1] + 1) for x in sc]
            for b in itertools.product(*rngs):
                a = dict(zip(sc, b))
                ok = True
                for (x, y), r in rel.items():
                    t = '<' if a[x] < a[y] else ('=' if a[x] == a[y] else '>')
                    if t != r:
                        ok = False
                        break
                if ok:
                    val = value_fn(c, a)
                    break
            tot *= val
        return tot

    def field_of(self, a):
        """The fields of an assignment a (tuple of values of the tasks)."""
        it = []
        for x, y, _, _ in self.items:
            kx, ky = self.key(x, a[x]), self.key(y, a[y])
            j = self.first_diff(kx, ky)
            it.append((j, self.bit(kx, j)))
        bd = []
        for v in range(self.n):
            k = self.key(v, a[v])
            bd.append((self.first_diff(self.alpha(v), k), self.first_diff(self.omega(v), k)))
        return (tuple(it), tuple(bd))

    def extends(self, a, f):
        for i, (x, y, _, _) in enumerate(self.items):
            kx, ky = self.key(x, a[x]), self.key(y, a[y])
            j = self.first_diff(kx, ky)
            if j == 'eq' or (j, self.bit(kx, j)) != f[0][i]:
                return False
        for v in range(self.n):
            k = self.key(v, a[v])
            if not self.alpha(v) <= k <= self.omega(v):
                return False
            if (self.first_diff(self.alpha(v), k), self.first_diff(self.omega(v), k)) != f[1][v]:
                return False
        return True

    def assignments(self):
        return itertools.product(*[range(lo, hi + 1) for lo, hi in self.doms])


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[a] = b
        return True
