# It tests thm:tandon-width (the residue tables of its proof) in paper/main.tex.
# Letters used below: Theorem W = thm:tandon-width, Corollary K = cor:components-width,
# Corollary D = cor:sigma-rho, Corollary M = cor:class-counts; 'width constraints' are the
# wide constraints, 'further variables' the auxiliary variables, 'block counters' the prefix-sum counters.
"""Brute-force check of the residue tables in the proof of thm:tandon-width.

For random tiny instances (shared Boolean
variables u, further variables with domains of size 2 to 5, rational constraint values
f_c = num/q_c with integer numerators including zeros, negative values and nonzero multiples
of the prime pi), the width network of Step 2 is built literally:

  * width groups = intervals of the (randomly ordered) list of width constraints, either a
    random cut into 1..3 intervals or the greedy cut with J_W = ceil(min(L^(1/4), L/B)) and
    bound L/J_W + B;
  * every variable x of the width part has a copy in each group G_1 < ... < G_k that contains
    a constraint with x in its scope; for i < k a bundle of ceil(log2 |Dom_x|) wires joins
    G_i and G_{i+1}; for a shared u the wire y_u joins an external node standing for the group
    of the gate g_u (whose table is [y_u = a(u)]) and G_1; a further variable with k = 1 is
    internal to G_1 and has no wire;
  * T_G(omega) is the residue in {0, ..., pi-1} of the sum, over the assignments of the
    internal variables of G, of prod_{c in G} q_c f_c, where every copy equals the value
    carried by its bundles (0 if the bundles of a copy disagree), and T_G(omega) = 0 if a
    bundle carries a code that is not a value of its variable.

A(a) = sum over all wire settings omega of [wires y_u = a] prod_G T_G(omega).

Checks, for every instance, grouping and assignment a of U:
  (a) A(a) == sum_{phi_W} prod_c q_c f_c(a, phi_W) (mod pi), computed with exact fractions
      as q * sum prod f_c;
  (b) 0 <= A(a) <= 2^mu (pi-1)^{#groups}, and <= 2^mu (pi-1)^{J_W} for the greedy grouping,
      with mu as DEFINED in the note: log2 of the largest number, over a, of distinct
      restrictions to X_W^(2) (further variables in >= 2 width constraints) of the
      extensions phi_W of a at which every width constraint is nonzero;
      also: the number of omega with prod_G T_G(omega) != 0 is <= 2^mu, and every such omega
      decodes to (a, values of the boundary variables) that extend to a phi_W with all f_c
      nonzero (the injection of Step 2);
  (c) number of new wires <= 2L; wires charged to the group they enter (bundles entering G,
      and the wire y_u into G_1) <= 2 w(G); degree of G <= 4 w(G); number of internal
      assignments of G <= 2^{w(G)} (entry time); for the greedy grouping: at most J_W
      groups, each of width <= L/J_W + B, degree <= 4(L/J_W + B), L/J_W + B <= L^(3/4) + 2B.
Statistics: how often the bounds are tight; how mu compares with mu_bd (restrictions to the
boundary variables, the quantity the proof actually uses) and with h_v1 (log2 of the largest
number of nonzero extensions, the multiplicity of version 1).

Run: python3 -I wide_residue_tables.py [trials] [seed] [maxU maxF wirecap maxC] [mutation|none] [minwires]
Mutations (self-tests; each must make a check fail):
  no-agreement     a copy takes the code of its incoming bundle and ignores the outgoing one
  no-domain-check  a code that is not a value is read as (code mod |Dom|)
  no-gate-wire     the factor [y_u = a(u)] of the group of g_u is dropped
  no-reduction     T_G is the integer sum, not its residue in {0..pi-1}
  mu-singletons    mu computed from the further variables in exactly one width constraint
  count-half       checks #contributing omega <= 2^mu / 2 (when mu >= 1)
  degree-2         checks degree <= 2 w(G) instead of 4 w(G)
  double-charge    charges every bundle to both of its ends and checks <= 2 w(G)
"""
import itertools
import math
import random
import sys
from fractions import Fraction


def clog2(q):
    """ceil(log2 q) for an integer q >= 1."""
    return (q - 1).bit_length()


MAXU, MAXF, WIRECAP, MAXC, MUTATION, MINWIRES = 3, 3, 12, 5, None, 0


def random_instance(rng):
    nU = rng.randint(0, MAXU)
    nF = rng.randint(1, MAXF)
    p = rng.choice([2, 3, 5, 7])
    dom = {}
    for i in range(nU):
        dom[('u', i)] = 2
    for j in range(nF):
        dom[('x', j)] = rng.choice([2, 2, 3, 3, 4, 5])
    allvars = list(dom)
    further = [v for v in allvars if v[0] == 'x']
    nC = rng.randint(1, MAXC)
    scopes = []
    for _ in range(nC):
        size = rng.randint(1, min(3, len(allvars)))
        scopes.append(tuple(sorted(rng.sample(allvars, size))))
    for x in further:  # every further variable lies in some width constraint (sec:prelim)
        if not any(x in s for s in scopes):
            k = rng.randrange(len(scopes))
            scopes[k] = tuple(sorted(set(scopes[k]) | {x}))
    mode = rng.random()  # sometimes force many zeros (sparse supports, small mu)
    constraints = []
    for s in scopes:
        q = rng.choice([1, 1, 2, 3, 6])
        num = {}
        for vals in itertools.product(*[range(dom[v]) for v in s]):
            r = rng.random()
            if r < (0.6 if mode < 0.3 else 0.2):
                val = 0
            elif r < (0.7 if mode < 0.3 else 0.3):
                val = p * rng.choice([-2, -1, 1, 2])  # nonzero but == 0 mod p
            else:
                val = rng.randint(-5, 5)
            num[vals] = val  # q_c f_c = val, f_c = val / q
        constraints.append((s, num, q))
    rng.shuffle(constraints)
    return dom, constraints, p


def width(dom, scope):
    return sum(math.log2(dom[v]) for v in scope)


def numval(c, assign):
    s, num, q = c
    return num[tuple(assign[v] for v in s)]


def random_intervals(nC, k, rng):
    cuts = sorted(rng.sample(range(1, nC), k - 1))
    bounds = [0] + cuts + [nC]
    return [list(range(bounds[i], bounds[i + 1])) for i in range(k)]


def greedy_intervals(widths, bound):
    groups, cur, curw = [], [], 0.0
    for i, w in enumerate(widths):
        if cur and curw + w > bound + 1e-9:
            groups.append(cur)
            cur, curw = [], 0.0
        cur.append(i)
        curw += w
    if cur:
        groups.append(cur)
    return groups


def build_network(dom, constraints, groups):
    """wires: list of (var, bit, tail, head); tail/head are group indices or ('gate', u).
    Per group: copies, internal variables, incoming and outgoing bundles."""
    allvars = sorted({v for s, _, _ in constraints for v in s})
    U = [v for v in allvars if v[0] == 'u']
    gvars = [sorted({v for ci in g for v in constraints[ci][0]}) for g in groups]
    wires = []
    bin_ = [dict() for _ in groups]
    bout = [dict() for _ in groups]
    internal = [[] for _ in groups]
    boundary = []
    first_bundle = {}
    for v in allvars:
        chain = [gi for gi in range(len(groups)) if v in gvars[gi]]
        b = clog2(dom[v])
        if v[0] == 'u':
            ids = []
            for t in range(b):
                wires.append((v, t, ('gate', v), chain[0]))
                ids.append(len(wires) - 1)
            bin_[chain[0]][v] = ids
        elif len(chain) == 1:
            internal[chain[0]].append(v)
        else:
            boundary.append(v)
        for i in range(len(chain) - 1):
            ids = []
            for t in range(b):
                wires.append((v, t, chain[i], chain[i + 1]))
                ids.append(len(wires) - 1)
            bout[chain[i]][v] = ids
            bin_[chain[i + 1]][v] = ids
            if i == 0:
                first_bundle[v] = ids
    info = []
    for gi, g in enumerate(groups):
        inc = sorted(set(w for ids in bin_[gi].values() for w in ids) |
                     set(w for ids in bout[gi].values() for w in ids))
        info.append(dict(cons=g, vars=gvars[gi], internal=internal[gi], bin=bin_[gi],
                         bout=bout[gi], incident=inc,
                         width=sum(width(dom, constraints[ci][0]) for ci in g)))
    return wires, info, U, boundary, first_bundle


def decode(bits):
    return sum(bit << t for t, bit in enumerate(bits))


def group_table(dom, constraints, G, p):
    """Table of G: dict from the setting of its incident wires (tuple, in the order of
    G['incident']) to T_G in {0..p-1} (or the integer sum under no-reduction)."""
    inc = G['incident']
    pos = {w: i for i, w in enumerate(inc)}
    table = {}
    ints = G['internal']
    for setting in itertools.product(range(2), repeat=len(inc)):
        copy_val = {}
        ok = True
        for v in G['vars']:
            if v in ints:
                continue
            codes = []
            for side in ('bin', 'bout'):
                if v in G[side]:
                    codes.append(decode([setting[pos[w]] for w in G[side][v]]))
            assert codes, 'non-internal copy without a bundle'
            if MUTATION == 'no-agreement':
                codes = codes[:1]
            if len(set(codes)) != 1:
                ok = False
                break
            c = codes[0]
            if c >= dom[v]:
                if MUTATION == 'no-domain-check':
                    c = c % dom[v]
                else:
                    ok = False
                    break
            copy_val[v] = c
        if not ok:
            table[setting] = 0
            continue
        tot = 0
        for vals in itertools.product(*[range(dom[v]) for v in ints]):
            assign = dict(copy_val)
            assign.update(zip(ints, vals))
            prod = 1
            for ci in G['cons']:
                prod *= numval(constraints[ci], assign)
            tot += prod
        table[setting] = tot if MUTATION == 'no-reduction' else tot % p
    return table


def multiplicities(dom, constraints, U, boundary):
    """mu as defined in the note, mu_bd (boundary variables), h_v1 (all nonzero extensions),
    and mu computed from the variables in exactly one constraint (mutation)."""
    further = sorted({v for s, _, _ in constraints for v in s if v[0] == 'x'})
    occ = {x: sum(1 for s, _, _ in constraints if x in s) for x in further}
    X2 = [x for x in further if occ[x] >= 2]
    X1 = [x for x in further if occ[x] == 1]
    best = dict(mu=0, bd=0, v1=0, single=0)
    per_a = {}
    for a in itertools.product(range(2), repeat=len(U)):
        aa = dict(zip(U, a))
        r2, rb, r1, cnt = set(), set(), set(), 0
        nz_ext = []
        for vals in itertools.product(*[range(dom[v]) for v in further]):
            assign = dict(aa)
            assign.update(zip(further, vals))
            if all(numval(c, assign) != 0 for c in constraints):
                cnt += 1
                r2.add(tuple(assign[x] for x in X2))
                rb.add(tuple(assign[x] for x in boundary))
                r1.add(tuple(assign[x] for x in X1))
                nz_ext.append(assign)
        per_a[a] = (rb, nz_ext)
        best['mu'] = max(best['mu'], len(r2))
        best['bd'] = max(best['bd'], len(rb))
        best['v1'] = max(best['v1'], cnt)
        best['single'] = max(best['single'], len(r1))
    lg = {k: (math.log2(v) if v > 0 else 0.0) for k, v in best.items()}
    return lg, best, per_a, X2


def check(dom, constraints, groups, p, stats, greedy_bound=None, JW=None):
    wires, info, U, boundary, first_bundle = build_network(dom, constraints, groups)
    L = sum(width(dom, s) for s, _, _ in constraints)
    q = 1
    for _, _, qc in constraints:
        q *= qc
    k = len(groups)
    # (c) sizes
    nw = len(wires)
    assert nw <= 2 * L + 1e-9, ('wires <= 2L', nw, L)
    stats['wire_ratio'] = max(stats['wire_ratio'], nw / (2 * L))
    charged = [0] * k
    both = [0] * k
    for (v, t, tail, head) in wires:
        charged[head] += 1
        both[head] += 1
        if tail != ('gate', v):
            both[tail] += 1
    for gi, G in enumerate(info):
        w = G['width']
        assert charged[gi] <= 2 * w + 1e-9, ('charged <= 2w(G)', charged[gi], w)
        if MUTATION == 'double-charge':
            assert both[gi] <= 2 * w + 1e-9, ('double-charge <= 2w(G)', both[gi], w)
        deg = len(G['incident'])
        assert deg <= 4 * w + 1e-9, ('degree <= 4w(G)', deg, w)
        if MUTATION == 'degree-2':
            assert deg <= 2 * w + 1e-9, ('degree <= 2w(G)', deg, w)
        stats['deg_ratio'] = max(stats['deg_ratio'], deg / (4 * w))
        stats['charge_ratio'] = max(stats['charge_ratio'], charged[gi] / (2 * w))
        nint = 1
        for v in G['internal']:
            nint *= dom[v]
        assert nint <= 2 ** w + 1e-9, ('internal assignments <= 2^w(G)', nint, w)
        if greedy_bound is not None:
            assert w <= greedy_bound + 1e-9, ('greedy width', w, greedy_bound)
            assert deg <= 4 * greedy_bound + 1e-9, ('greedy degree', deg, greedy_bound)
    if JW is not None:
        assert k <= JW, ('at most J_W groups', k, JW)
    # tables and contraction
    tables = [group_table(dom, constraints, G, p) for G in info]
    gate_ids = {wid: v for wid, (v, t, tail, head) in enumerate(wires) if tail == ('gate', v)}
    A = {a: 0 for a in itertools.product(range(2), repeat=len(U))}
    contributing = {a: [] for a in A}
    for omega in itertools.product(range(2), repeat=nw):
        prod = 1
        for gi, G in enumerate(info):
            prod *= tables[gi][tuple(omega[w] for w in G['incident'])]
            if prod == 0:
                break
        if prod == 0:
            continue
        if MUTATION == 'no-gate-wire':
            for a in A:  # the indicator [wire = a(u)] is dropped: every a gets every omega
                A[a] += prod
                contributing[a].append(omega)
            continue
        a = tuple(omega[[w for w, v in gate_ids.items() if v == u][0]] for u in U)
        A[a] += prod
        contributing[a].append(omega)
    lg, best, per_a, X2 = multiplicities(dom, constraints, U, boundary)
    mu = lg['single'] if MUTATION == 'mu-singletons' else lg['mu']
    further = sorted({v for s, _, _ in constraints for v in s if v[0] == 'x'})
    assert lg['bd'] <= lg['mu'] + 1e-12 <= lg['v1'] + 2e-12
    stats['mu_lt_v1'] += lg['mu'] < lg['v1'] - 1e-12
    stats['bd_lt_mu'] += lg['bd'] < lg['mu'] - 1e-12
    stats['groupings'] += 1
    for a in A:
        aa = dict(zip(U, a))
        exact = Fraction(0)
        for vals in itertools.product(*[range(dom[v]) for v in further]):
            assign = dict(aa)
            assign.update(zip(further, vals))
            pr = Fraction(1)
            for (s, num, qc) in constraints:
                pr *= Fraction(num[tuple(assign[v] for v in s)], qc)
            exact += pr
        qZ = q * exact
        assert qZ.denominator == 1
        # (a)
        assert (A[a] - qZ.numerator) % p == 0, ('(a) congruence', a, A[a], qZ, p)
        # (b)
        bound_k = (2 ** mu) * (p - 1) ** k
        assert 0 <= A[a] <= bound_k + 1e-6, ('(b) 0 <= A <= 2^mu (p-1)^k', a, A[a], mu, p, k)
        if JW is not None:
            assert A[a] <= (2 ** mu) * (p - 1) ** JW + 1e-6, ('(b) with J_W', A[a])
        ncontr = len(contributing[a])
        assert ncontr <= 2 ** mu + 1e-9, ('#contributing <= 2^mu', ncontr, mu)
        if MUTATION == 'count-half' and lg['mu'] >= 1:
            assert ncontr <= 2 ** mu / 2 + 1e-9, ('count-half', ncontr, mu)
        # the injection: contributing omega -> boundary values that extend to a nonzero phi_W
        rb, nz_ext = per_a[a]
        seen = set()
        for omega in contributing[a]:
            key = tuple(decode([omega[w] for w in first_bundle[x]]) for x in boundary)
            assert key in rb, ('contributing omega does not extend', a, key)
            seen.add(key)
        assert len(seen) == ncontr, 'omega -> boundary values not injective'
        stats['assignments'] += 1
        if A[a] == bound_k and A[a] > 0:
            stats['tight_A'] += 1
            if p > 2:
                stats['tight_A_p>2'] += 1
        if ncontr == 2 ** mu and ncontr > 0:
            stats['tight_count'] += 1
        if ncontr == len(rb) and ncontr > 0:
            stats['count_eq_bd'] += 1
    stats['maxwires'] = max(stats['maxwires'], nw)
    stats['wirehist'][nw] = stats['wirehist'].get(nw, 0) + 1
    stats['maxmu'] = max(stats['maxmu'], lg['mu'])
    return nw


def side_checks():
    for qq in range(2, 10 ** 5):
        assert clog2(qq) <= 2 * math.log2(qq) + 1e-12
    for L in range(1, 3000):
        for B in range(1, L + 1, max(1, L // 50)):
            J = math.ceil(min(L ** 0.25, L / B))
            assert L / J + B <= L ** 0.75 + 2 * B + 1e-9, (L, B)
            assert L / J <= max(L ** 0.75, B) + 1e-9, (L, B)


def main():
    global MAXU, MAXF, WIRECAP, MAXC, MUTATION, MINWIRES
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    if len(sys.argv) > 6:
        MAXU, MAXF, WIRECAP, MAXC = (int(sys.argv[i]) for i in range(3, 7))
    if len(sys.argv) > 7:
        MUTATION = None if sys.argv[7] == 'none' else sys.argv[7]
    if len(sys.argv) > 8:
        MINWIRES = int(sys.argv[8])
    rng = random.Random(seed)
    stats = dict(instances=0, groupings=0, assignments=0, greedy=0, maxwires=0, maxmu=0.0,
                 tight_A=0, **{'tight_A_p>2': 0}, tight_count=0, count_eq_bd=0, mu_lt_v1=0, bd_lt_mu=0,
                 wire_ratio=0.0, deg_ratio=0.0, charge_ratio=0.0, primes={}, ngroups={},
                 wirehist={})
    done = 0
    while done < trials:
        dom, constraints, p = random_instance(rng)
        nC = len(constraints)
        k = rng.randint(1, min(4, nC))
        groups = random_intervals(nC, k, rng)
        wires, _, _, _, _ = build_network(dom, constraints, groups)
        if len(wires) > WIRECAP or len(wires) < MINWIRES:
            continue
        check(dom, constraints, groups, p, stats)
        widths = [width(dom, s) for s, _, _ in constraints]
        L, B = sum(widths), max(widths)
        JW = math.ceil(min(L ** 0.25, L / B))
        bound = L / JW + B
        gg = greedy_intervals(widths, bound)
        w2, _, _, _, _ = build_network(dom, constraints, gg)
        if len(w2) <= WIRECAP:
            check(dom, constraints, gg, p, stats, greedy_bound=bound, JW=JW)
            stats['greedy'] += 1
        stats['instances'] += 1
        stats['primes'][p] = stats['primes'].get(p, 0) + 1
        stats['ngroups'][k] = stats['ngroups'].get(k, 0) + 1
        done += 1
    side_checks()
    print('all checks passed (mutation = %s)' % MUTATION)
    print(stats)


if __name__ == '__main__':
    main()
