#!/usr/bin/env python3
"""Check G1d of sec:own-encoding (main.tex): lemma enc:record-identity end to end.

Random instances I_0 with n0 <= 3 variables, one further order-invariant
constraint, at most three comparisons and |U| = 1 (f1_common), their normal
form I_1 (enc:def-normal), Delta_s = 1 and Delta_s = 2 (with Delta_s = 1 no task
is ever selected, as selection needs out-degree 2), h = 1, t_0 = 1 (so
P_1 = 1 and every set V_h^b with every choice of allowed keys is an
exterior branch).  All
exterior branches (enc:def-strip, every round choice), all order records
of every branch (g1_common, every slot over its domain, every choice of
origins), their error words, and:
  (1) for every assignment a of I_1, the number of pairs (b, r) with r a
      zero-error record of R_b whose retained arcs a satisfies with keys in
      I^b is 1 if a satisfies every comparison and 0 otherwise; so the sum
      over b, zero-error r and these a of A(a_U) prod f_c(a) is Z_A(I_0),
      for random A;
  (2) for zero-error records r (some with no such assignment), the inner
      sum of enc:record-identity over the fields f of Gamma(b, r) passing
      the direction checks, with the Kruskal tree T*, equals the sum of
      A(a_U) prod f_c(a) over these assignments (enc:count for
      Gamma(b, r), with alpha^b, omega^b and the copy path anchor,
      permanent ports, hosted ports); fields are restricted to those whose
      anchor pins agree, as in check F1c (sound: other fields are
      pin-inconsistent with every tree);
  (3) on the smallest Gamma(b, r), for every field passing the direction
      checks, the tree tests (naming: least vertex of the component) hold
      among all spanning trees containing the copy edges exactly for T*.
Mutation (must be detected, by a multiplicity 2 in (1)): the quota of (D1)
omitted.  (The strip mutation of G1a needs two tasks of out-degree above
Delta_s in one round, which three comparisons do not give; (Z3) is void for h = 1, as a claim of level 0 has the claimed
pair as its only origin, and guards and witnesses need four tasks in one
layer of the normal form, which n0 <= 3 does not give; check G1b covers
these three mutations.)
Deviation from enc:checks: the sum over spanning trees is taken with T*
(enc:kruskal), and all spanning trees are enumerated only in (3).
Run: python3 -I checks/g1_d_identity.py   Prints "[result] PASS"/"FAIL".
"""
import itertools
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f1_common import Instance, NormalForm, Structure, UF, order_type, random_A  # noqa: E402
from f1_record_identity import local_fields, Instance_value  # noqa: E402
from g1_common import Branch, NONE  # noqa: E402

SEED = 20261231


def small_instance(rnd):
    n0 = rnd.randint(2, 3)
    doms = []
    for _ in range(n0):
        lo = rnd.randint(0, 1)
        doms.append((lo, lo + rnd.randint(0, 1)))
    U = [rnd.randrange(n0)]
    doms[U[0]] = (0, 1)
    cons = []
    if n0 == 3 and rnd.random() < 0.6:
        # two comparisons from one tail (or into one head): out- or in-degree 2
        x = rnd.randrange(n0)
        ys = [y for y in range(n0) if y != x]
        kind = rnd.choice(['le', 'lt'])
        if rnd.random() < 0.5:
            cons += [(kind, (x, y), None) for y in ys]
        else:
            cons += [(kind, (y, x), None) for y in ys]
    for _ in range(rnd.randint(0 if cons else 1, 3 - len(cons))):
        x, y = rnd.sample(range(n0), 2)
        cons.append((rnd.choice(['le', 'le', 'lt']), (x, y), None))
    k = rnd.randint(2, min(3, n0))
    sc = tuple(rnd.sample(range(n0), k))
    data = {}
    for t in itertools.product(range(k), repeat=k):
        if t == order_type(t):
            data[t] = int(rnd.random() < 0.75)
    cons.append(('oi', sc, data))
    return Instance(doms, cons, U)


def strip_branches(nf, Delta, n, mutate=False):
    """All strip branches of enc:def-strip: (final intervals, final arcs)."""
    arcs = frozenset(nf.arcs)
    top = (1 << nf.D) - 1
    out = []

    def allowed(v, iv):
        lo, hi = nf.doms[v]
        return [nf.key(v, x) for x in range(lo, hi + 1) if iv[0] <= nf.key(v, x) <= iv[1]]

    def rec(iv, E, phase):
        deg = [0] * n
        for x, y in E:
            deg[x if phase == 'fwd' else y] += 1
        X = [v for v in range(n) if deg[v] > Delta]
        if not X:
            if phase == 'fwd':
                rec(iv, E, 'bwd')
            else:
                out.append((tuple(iv), E))
            return
        for vs in X:
            for ks in allowed(vs, iv[vs]):
                new = list(iv)
                new[vs] = (ks, ks)
                if phase == 'fwd':
                    nb = {y for x, y in E if x == vs}
                    for u in X:
                        if u != vs and not mutate:
                            new[u] = (new[u][0], min(new[u][1], ks - 1))
                    for t in nb:
                        new[t] = (max(new[t][0], ks + 1), new[t][1])
                    E2 = frozenset(a for a in E if not (a[0] in X and a[1] in nb))
                else:
                    nb = {x for x, y in E if y == vs}
                    for u in X:
                        if u != vs:
                            new[u] = (max(new[u][0], ks + 1), new[u][1])
                    for t in nb:
                        new[t] = (new[t][0], min(new[t][1], ks - 1))
                    E2 = frozenset(a for a in E if not (a[0] in nb and a[1] in X))
                if all(allowed(v, new[v]) for v in range(n)):
                    rec(new, E2, phase)

    rec([(nf.key(v, nf.doms[v][0]), nf.key(v, nf.doms[v][1])) for v in range(n)], arcs, 'fwd')
    return out, allowed


class G1Struct(Structure):
    """Gamma(b, r) of enc:def-copy: items = test pairs, then retained arcs;
    copy path: anchor, permanent ports, hosted ports; bounds alpha^b, omega^b."""

    def __init__(self, nf, retained, ab, wb):
        self.ab, self.wb = ab, wb
        Structure.__init__(self, nf.n, nf.doms, nf.iota, nf.Dval, nf.Dio, [], nf.tests,
                           nf.further, nf.bot, nf.I1.U)
        # rebuild with the items in the order tests, retained arcs
        self.items = [(x, y, 'test', ci) for x, y, ci in nf.tests] + \
                     [(x, y, 'arc', None) for x, y in retained]
        n = nf.n
        nv = n
        ports = {v: [] for v in range(n)}
        self.port = []
        for (x, y, _, _) in self.items:
            ports[x].append(nv)
            ports[y].append(nv + 1)
            self.port.append((nv, nv + 1))
            nv += 2
        self.task_of = list(range(n)) + [None] * (nv - n)
        for v in range(n):
            for p in ports[v]:
                self.task_of[p] = v
        self.nv = nv
        edges = []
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

    def alpha(self, v):
        return self.ab[v]

    def omega(self, v):
        return self.wb[v]


def field_sum(S, A):
    tot = 0
    for f in local_fields(S):
        T = S.kruskal(f)
        pc, F = S.pin_consistent_and_F(f, T)
        if pc and S.varpi(f, Instance_value):
            tot += (1 << F) * A[S.aU(f)]
    return tot


def run_instance(I0, rnd, mut=frozenset(), do_fields=True, stats=None, Delta=1):
    nf = NormalForm(I0)
    if nf.zero:
        return None
    n = nf.n
    A = random_A(rnd, I0.U)
    asg = list(itertools.product(*[range(lo, hi + 1) for lo, hi in nf.doms]))
    keyv = {a: tuple(nf.key(v, a[v]) for v in range(n)) for a in asg}
    weight = {}
    for a in asg:
        w = A[tuple(a[u] for u in I0.U)]
        for c in nf.further:
            w *= nf.I1.value(c, a)
        weight[a] = w
    sat_all = {a for a in asg if all(keyv[a][x] < keyv[a][y] for x, y in nf.arcs)}
    mult = {a: 0 for a in asg}
    total = 0
    fails = []
    nb = 0
    field_tests = 0
    SB, allowed = strip_branches(nf, Delta, n, 'strip-no-upper' in mut)
    for iv, E in SB:
        arcs = sorted(E)
        al = [allowed(v, iv[v]) for v in range(n)]
        Bfree = Branch(n, arcs, 1, [1], (), {}, 0, mut)
        allrec = Bfree.records(check_D6=False)
        groups = {}
        for r in allrec:
            groups.setdefault(frozenset(Bfree.V(r, 1)), []).append(r)
        inside = [a for a in asg if all(iv[v][0] <= keyv[a][v] <= iv[v][1] for v in range(n))]
        for k in range(n + 1):
            for S in itertools.combinations(range(n), k):
                for keys in itertools.product(*[al[v] for v in S]):
                    nb += 1
                    kb = dict(zip(S, keys))
                    B = Branch(n, arcs, 1, [1], S, kb, 0, mut)
                    ab = [kb[v] if v in kb else min(al[v]) for v in range(n)]
                    wb = [kb[v] if v in kb else max(al[v]) for v in range(n)]
                    inb = [a for a in inside if all(keyv[a][v] == kb[v] for v in S)]
                    for r in groups.get(frozenset(S), []):
                        if any(B.zword(r)):
                            continue
                        ret = B.retained(r)
                        Ar = [a for a in inb if all(keyv[a][x] < keyv[a][y] for x, y in ret)]
                        s_asg = 0
                        for a in Ar:
                            mult[a] += 1
                            s_asg += weight[a]
                        total += s_asg
                        if do_fields and field_tests < 6 and (Ar or rnd.random() < 0.02):
                            St = G1Struct(nf, ret, ab, wb)
                            nloc = sum(1 for _ in itertools.islice(local_fields(St), 3001))
                            if nloc <= 3000:
                                field_tests += 1
                                if field_sum(St, A) != s_asg:
                                    fails.append('field sum')
                                if stats is not None and St.nv <= 15:
                                    stats['tree'] += tree_tests_ok(St, fails)
    for a in asg:
        if mult[a] != (1 if a in sat_all else 0):
            fails.append('multiplicity')
            break
    if total != I0.ZA(A):
        fails.append('total')
    if stats is not None:
        stats['branches'] += nb
        stats['fields'] += field_tests
        stats['rounds'] += any(len(E) < len(set(nf.arcs)) for _, E in SB)
    return fails


def tree_tests_ok(S, fails):
    trees = list(S.spanning_trees())
    done = 0
    for f in itertools.islice(local_fields(S), 20):
        Ts = S.kruskal(f)
        for T in trees:
            if S.tree_tests(f, T) != (T == Ts):
                fails.append('tree tests')
        done = 1
    return done


def main():
    t0 = time.time()
    rnd = random.Random(SEED)
    stats = {'branches': 0, 'fields': 0, 'rounds': 0, 'tree': 0}
    n_inst = fails = nonzero = 0
    while n_inst < 100:
        I0 = small_instance(rnd)
        f = run_instance(I0, rnd, stats=stats, Delta=1 + n_inst % 2)
        if f is None:
            continue
        n_inst += 1
        nonzero += I0.ZA({k: 1 for k in [(0,), (1,)]}) > 0
        if f:
            fails += 1
            print("  FAIL", I0.doms, I0.cons, f[:3])
    print("instances %d (nonzero %d, with strip rounds %d), exterior branches %d, field sums %d, "
          "tree-test sets %d, failures %d"
          % (n_inst, nonzero, stats['rounds'], stats['branches'], stats['fields'], stats['tree'], fails))
    det = {}
    for m in ('no-quota',):
        rnd = random.Random(SEED + 5)
        det[m] = False
        for k in range(300):
            I0 = small_instance(rnd)
            f = run_instance(I0, rnd, mut={m}, do_fields=False, Delta=1 + k % 2)
            if f:
                det[m] = True
                break
        print("mutation %s detected:" % m, det[m])
    print("time %.1fs" % (time.time() - t0))
    ok = fails == 0 and all(det.values()) and stats['rounds'] > 5 and stats['fields'] > 20 and stats['tree'] > 0
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
