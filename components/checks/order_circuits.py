#!/usr/bin/env python3
"""Checks of the proof of thm:tandon in main.tex: the translation of a Ring CSP into the input of
the weighted grid theorem of Tandon (arXiv:2612.36006, https://arxiv.org/abs/2612.36006, Sec. 2).

Written for the paper.  An instance as in thm:tandon has integer variables with intervals of
integers as domains, comparisons x <= x' or x < x', and further order-invariant constraints
(def:order-invariant) with rational values (zeros and negative values included), among them
constraints on at most one variable and constraints that read Boolean variables through a
variable bot with domain {0}.  The translation T (proof of thm:tandon): the variables are the
tasks, their domains the allowed intervals (weight 1: the polynomial 1), q = max + 1, the
comparisons are kept, and for every constraint c that is not a comparison the circuit tests the
pairs of variables of S_c (each test delivers its outcome <, = or > in two bits by a fixed code)
and has, for every order type o of the assignments in Dom(S_c), a gate g_{c,o} that outputs 1
exactly if the outcomes are those of o, with weight f_c(o) at output 1; all other weights are 1
and the output gate is the constant 1.  Gates have fan-in at most 2 (truth tables).  Tandon's
sum is computed by an evaluator that reads only the translated input: the sum over the maps in
the intervals that satisfy the comparisons and that the circuit accepts of the product of the
interval weights at the values and of every gate's weight at the output that it computes.

What is tested (a pass is evidence at these sizes, not a proof):
  A0  two assignments of a scope have the same order type in the sense of def:order-invariant
      (a(x) < a(x') for all x, x' in S_c) exactly if the pair tests on S_c have the same
      outcomes (exhaustive on every scope of every instance);
  A1  Z(I), summed over all assignments from the constraint tables, equals Tandon's sum on T(I),
      exactly (fractions);
  A2  at every assignment of the domains (also those violating comparisons), exactly one gate
      g_{c,o} of every constraint c outputs 1, the one of the type of a|S_c, and the product of
      the weights of the gates of c is f_c(a|S_c);
  A3  sizes and Tandon's conditions: at most 3^(B^2) order types (Fubini numbers) and at most
      B^2 tests per constraint; circuit size r' = tests + gates + wires <= c_B (r + 1) with
      c_B = B^2 + 3^(B^2) (3 B^2 + 2) + 2; one interval per task (sum log2(1 + k_v) = n <=
      (n + r') lambda) and degree 0 (sum d_v = 0 <= n + r');
  A4  the parameters: for n_0 up to 10^7 and S <= (n_0 + 2)^k - 2, k <= 4: ell(S) <= k ell(n_0),
      lambda(n_0) <= lambda(S) <= lambda(n_0) + ceil(log2 k), log2(2 lambda(S)) <=
      (1 + ceil(log2 k)) log2(2 lambda(n_0)); hence Tandon's exponent, with ell and lambda at
      n_0 and r' <= c_B (r + 1), is at most 2 c_B sqrt(k) tau-hat(n_0 + r) and at most
      2 c_B sqrt(k) (1 + ceil(log2 k)) tau(n_0 + m_0 + r), and log2(n_0 + 2) <= 3 tau(n_0)
      (the factor poly(n_0)), on a grid of values.
Mutations, each of which must be detected by A1 on some instance:
  M1  the weight f_c(o) at output 0 of g_{c,o} and 1 at output 1;
  M2  tests that deliver only [a(x) < a(x')] for x before x' in the scope, so that ties merge
      with >: coarser gates, each weighted by f_c at its first assignment;
  M3  a further constraint that is not order-invariant (its value also depends on the parity of
      the value of its first variable), translated by its value at the first assignment of each
      order type: shows that def:order-invariant is what the translation needs;
  M4  strict comparisons translated as weak ones;
  M5  no gate for constraints on at most one variable (their constant value is lost).

Run:  python3 -I checks/order_circuits.py   (about 15 seconds).
Prints a final line "[result] PASS ..." or "[result] FAIL ...".
"""
import itertools
import math
import random
import sys
import time
from fractions import Fraction

SEED = 20261227
N_INSTANCES = 1500
N_LARGE = 300
N_A2 = 500            # instances on which A2 runs over all assignments
FAILS = []
CODE = {'<': (1, 0), '=': (0, 1), '>': (0, 0)}   # the fixed two-bit code of an outcome


def fail(msg):
    FAILS.append(msg)
    if len(FAILS) <= 10:
        print("  FAIL:", msg)


def outcome(u, v):
    return '<' if u < v else ('=' if u == v else '>')


def pair_type(vals):
    """Outcomes of the pair tests on a scope, pairs (i, j) with i < j in scope order."""
    k = len(vals)
    return tuple(outcome(vals[i], vals[j]) for i in range(k) for j in range(i + 1, k))


def def_type(vals):
    """Order type as in def:order-invariant: the set of ordered pairs (i, j) with a_i < a_j."""
    k = len(vals)
    return frozenset((i, j) for i in range(k) for j in range(k) if vals[i] < vals[j])


def coarse_type(vals):
    """Mutation M2: only [a(x_i) < a(x_j)] for i < j."""
    k = len(vals)
    return tuple('<' if vals[i] < vals[j] else '>=' for i in range(k) for j in range(i + 1, k))


def fubini(k):
    a = [1]
    for n in range(1, k + 1):
        a.append(sum(math.comb(n, i) * a[n - i] for i in range(1, n + 1)))
    return a[k]


def rand_value(rng):
    if rng.random() < 0.15:
        return Fraction(0)
    return Fraction(rng.randint(-3, 4), rng.randint(1, 3))


class Instance:
    def __init__(self):
        self.dom = {}       # variable -> (lo, hi), an interval of integers
        self.comps = []     # (x, x', strict)
        self.cons = []      # (scope tuple, {tuple of values: Fraction}) further constraints

    def values(self, x):
        lo, hi = self.dom[x]
        return range(lo, hi + 1)

    def scope_assignments(self, scope):
        return itertools.product(*(self.values(x) for x in scope))


def random_instance(rng, B, invariant=True):
    """Random instance; with invariant=False, one further constraint is made non-order-invariant."""
    I = Instance()
    kind = rng.random()
    if kind < 0.3:
        # Boolean variables read through bot, plus one integer variable
        nb = rng.randint(1, 4)
        I.dom['bot'] = (0, 0)
        for i in range(nb):
            I.dom[f'b{i}'] = (0, 1)
        if rng.random() < 0.5:
            I.dom['y'] = (0, rng.randint(1, 3))
    else:
        n0 = rng.randint(1, 6)
        Q = rng.randint(1, 5)
        for i in range(n0):
            lo = rng.randint(0, 1)
            hi = rng.randint(max(lo, 1), Q)
            if rng.random() < 0.1:
                lo = hi = rng.randint(0, Q)
            I.dom[f'x{i}'] = (lo, hi)
    names = sorted(I.dom)
    for _ in range(rng.randint(0, 4)):
        if len(names) >= 2:
            x, y = rng.sample(names, 2)
            I.comps.append((x, y, rng.random() < 0.5))
    for _ in range(rng.randint(0, 4)):
        k = rng.randint(0, min(B, len(names)))
        if rng.random() < 0.15:
            k = min(1, len(names))
        scope = tuple(rng.sample(names, k))
        types = {}
        tab = {}
        for vals in I.scope_assignments(scope):
            t = pair_type(vals)
            if t not in types:
                types[t] = rand_value(rng)
            tab[vals] = types[t]
        I.cons.append((scope, tab))
    if not invariant:
        cands = [i for i, (s, _) in enumerate(I.cons) if s and len(I.values(s[0])) >= 2]
        if not cands:
            return None
        i = rng.choice(cands)
        scope, tab = I.cons[i]
        I.cons[i] = (scope, {vals: v * (2 if vals[0] % 2 else 1) + (1 if vals[0] % 2 else 0)
                             for vals, v in tab.items()})
    return I


def Z_brute(I):
    names = sorted(I.dom)
    total = Fraction(0)
    for vals in itertools.product(*(I.values(x) for x in names)):
        a = dict(zip(names, vals))
        if not all((a[x] < a[y]) if s else (a[x] <= a[y]) for x, y, s in I.comps):
            continue
        p = Fraction(1)
        for scope, tab in I.cons:
            p *= tab[tuple(a[x] for x in scope)]
            if p == 0:
                break
        total += p
    return total


# ---------------------------------------------------------------- the translated input ----------
# tasks: list of names; intervals: {task: [(lo, hi, poly coefficients)]}; comparisons: list of
# (x, x', strict); tests: list of (x, x'); gates: list of (truth table, inputs), an input being
# ('t', test, bit) or ('g', gate); a truth table maps the tuple of input bits to 0 or 1;
# weights: list of (w0, w1); output: a gate index.

def translate(I, mutation=None):
    T = {'tasks': sorted(I.dom), 'comparisons': [], 'tests': [], 'gates': [], 'weights': [],
         'top': {}}
    T['intervals'] = {x: [(lo, hi, [Fraction(1)])] for x, (lo, hi) in I.dom.items()}
    T['q'] = max(hi for lo, hi in I.dom.values()) + 1
    for x, y, s in I.comps:
        T['comparisons'].append((x, y, False if mutation == 'M4' else s))
    gates, weights = T['gates'], T['weights']

    def gate(table, inputs, w=(Fraction(1), Fraction(1))):
        gates.append((table, inputs))
        weights.append(w)
        return len(gates) - 1

    for ci, (scope, tab) in enumerate(I.cons):
        k = len(scope)
        if mutation == 'M5' and k <= 1:
            continue
        pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
        tests = []
        for i, j in pairs:
            T['tests'].append((scope[i], scope[j]))
            tests.append(len(T['tests']) - 1)
        typer = coarse_type if mutation == 'M2' else pair_type
        first = {}
        for vals in I.scope_assignments(scope):
            first.setdefault(typer(vals), vals)
        for o, rep in first.items():
            val = tab[rep]                    # f_c(o): the value of f_c on type o
            w = (val, Fraction(1)) if mutation == 'M1' else (Fraction(1), val)
            if not pairs:
                g = gate({(): 1}, [], w)       # one order type: the constant 1
            else:
                prev = None
                for p, t in zip(range(len(pairs)), tests):
                    want = o[p]
                    if mutation == 'M2':
                        # the test delivers only the bit [<]; match it
                        table = {(b0, b1): int(b0 == (1 if want == '<' else 0))
                                 for b0 in (0, 1) for b1 in (0, 1)}
                    else:
                        table = {(b0, b1): int((b0, b1) == CODE[want]) for b0 in (0, 1) for b1 in (0, 1)}
                    last = p == len(pairs) - 1
                    m = gate(table, [('t', t, 0), ('t', t, 1)], w if (last and prev is None) else
                             (Fraction(1), Fraction(1)))
                    if prev is None:
                        prev = m
                    else:
                        andt = {(u, v): u & v for u in (0, 1) for v in (0, 1)}
                        prev = gate(andt, [('g', prev), ('g', m)], w if last else (Fraction(1), Fraction(1)))
                g = prev
            T['top'][(ci, o)] = g
    T['output'] = gate({(): 1}, [])
    return T


def circuit_size(T):
    return len(T['tests']) + len(T['gates']) + sum(len(inp) for _, inp in T['gates'])


def eval_gates(T, a):
    bits = [CODE[outcome(a[x], a[y])] for x, y in T['tests']]
    out = []
    for table, inputs in T['gates']:
        key = tuple(bits[i[1]][i[2]] if i[0] == 't' else out[i[1]] for i in inputs)
        out.append(table[key])
    return out


def tandon_sum(T):
    """Tandon's sum, read from the translated input only."""
    tasks = T['tasks']
    ranges = []
    for x in tasks:
        vals = []
        for lo, hi, poly in T['intervals'][x]:
            vals += [(v, poly) for v in range(lo, hi + 1) if 0 <= v < T['q']]
        ranges.append(vals)
    total = Fraction(0)
    for choice in itertools.product(*ranges):
        a = {x: v for x, (v, _) in zip(tasks, choice)}
        if not all((a[x] < a[y]) if s else (a[x] <= a[y]) for x, y, s in T['comparisons']):
            continue
        out = eval_gates(T, a)
        if out[T['output']] != 1:
            continue
        p = Fraction(1)
        for (v, poly) in choice:
            p *= sum(c * v ** e for e, c in enumerate(poly))
        for g, val in enumerate(out):
            p *= T['weights'][g][val]
            if p == 0:
                break
        total += p
    return total


def check_A0(I, stats):
    for scope, _ in I.cons:
        seen = {}
        for vals in I.scope_assignments(scope):
            dt, pt = def_type(vals), pair_type(vals)
            if seen.setdefault(dt, pt) != pt:
                fail(f"A0: def type and pair outcomes disagree on {scope}")
            stats['A0'] += 1
        if len(set(seen.values())) != len(seen):
            fail(f"A0: two def types with the same pair outcomes on {scope}")


def check_A2(I, T, stats):
    names = sorted(I.dom)
    for vals in itertools.product(*(I.values(x) for x in names)):
        a = dict(zip(names, vals))
        out = eval_gates(T, a)
        for ci, (scope, tab) in enumerate(I.cons):
            sv = tuple(a[x] for x in scope)
            ones = [o for (cj, o), g in T['top'].items() if cj == ci and out[g] == 1]
            if ones != [pair_type(sv)]:
                fail(f"A2: gates with output 1 for constraint {ci}: {ones}")
        # product of the weights of all gates equals the product of the further constraints
        p = Fraction(1)
        for g, val in enumerate(out):
            p *= T['weights'][g][val]
        q = Fraction(1)
        for scope, tab in I.cons:
            q *= tab[tuple(a[x] for x in scope)]
        if p != q:
            fail("A2: product of gate weights differs from the product of the constraints")
        stats['A2'] += 1


def check_A3(I, T, B, stats):
    cB = B * B + 3 ** (B * B) * (3 * B * B + 2) + 2
    r = len(I.cons)
    for scope, _ in I.cons:
        k = len(scope)
        nt = len({pair_type(v) for v in I.scope_assignments(scope)})
        if nt > fubini(k) or fubini(k) > 3 ** (k * k) or k * (k - 1) // 2 > B * B:
            fail(f"A3: {nt} types or tests on {k} variables")
    rp = circuit_size(T)
    if rp > cB * (r + 1):
        fail(f"A3: circuit size {rp} > c_B (r+1) = {cB * (r + 1)}")
    n = len(T['tasks'])
    ell = (n + 1).bit_length()
    lam = (2 * ell - 1).bit_length()
    if sum(math.log2(1 + len(iv)) for iv in T['intervals'].values()) > (n + rp) * lam:
        fail("A3: Tandon's condition on the numbers of intervals")
    if sum(len(poly) - 1 for iv in T['intervals'].values() for _, _, poly in iv) > n + rp:
        fail("A3: Tandon's condition on the degrees")
    stats['A3'] += 1
    stats['max_size_ratio'] = max(stats.get('max_size_ratio', 0), rp / (r + 1))


def ell_(S):
    return (S + 1).bit_length()          # ceil(log2(S + 2)) for S >= 0


def lam_(S):
    return (2 * ell_(S) - 1).bit_length()  # ceil(log2(2 ell(S)))


def tauhat(S):
    return S * lam_(S) ** 2 / math.sqrt(ell_(S))


def tau(S):
    return tauhat(S) / math.log2(2 * lam_(S))


def check_A4(stats):
    B = 3
    cB = B * B + 3 ** (B * B) * (3 * B * B + 2) + 2
    n0s = sorted({int(round(10 ** (e / 8))) for e in range(0, 57)})
    for n0 in n0s:
        if math.log2(n0 + 2) > 3 * tau(n0):
            fail(f"A4: log2(n0+2) > 3 tau(n0) at n0 = {n0}")
        L, lam = ell_(n0), lam_(n0)          # Tandon's L and lambda at the number of tasks
        for k in range(1, 5):
            top = (n0 + 2) ** k - 2
            Ss = sorted({n0, top} | {max(n0, int(top ** f)) for f in (0.3, 0.5, 0.7, 0.9)})
            ck = math.ceil(math.log2(k)) if k > 1 else 0
            for S in Ss:
                if not (ell_(S) <= k * L and lam <= lam_(S) <= lam + ck
                        and math.log2(2 * lam_(S)) <= (1 + ck) * math.log2(2 * lam)):
                    fail(f"A4: ell/lambda at n0 = {n0}, S = {S}, k = {k}")
                # split S - n0 into m0 and r in three ways
                for m0, r in ((S - n0, 0), (0, S - n0), ((S - n0) // 2, S - n0 - (S - n0) // 2)):
                    rp = cB * (r + 1)
                    e1 = (n0 + rp) * lam ** 2 / math.sqrt(L)
                    e2 = (n0 + m0 + rp) / math.log2(2 * lam) * lam ** 2 / math.sqrt(L)
                    if e1 > 2 * cB * math.sqrt(k) * tauhat(n0 + r) * (1 + 1e-12):
                        fail(f"A4: exponent vs tau-hat at n0 = {n0}, m0 = {m0}, r = {r}")
                    if e2 > 2 * cB * math.sqrt(k) * (1 + ck) * tau(n0 + m0 + r) * (1 + 1e-12):
                        fail(f"A4: exponent vs tau at n0 = {n0}, m0 = {m0}, r = {r}")
                    stats['A4'] += 1


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    stats = {'assignments': 0, 'A0': 0, 'A1': 0, 'A2': 0, 'A3': 0, 'A4': 0, 'nonzero': 0, 'neg': 0, 'small': 0,
             'bool': 0}
    insts = []
    while len(insts) < N_INSTANCES:
        B = rng.randint(1, 4)
        I = random_instance(rng, B)
        if math.prod(len(I.values(x)) for x in I.dom) > 4000:
            continue
        insts.append((I, B))
    n_large = 0
    while n_large < N_LARGE:
        B = rng.randint(2, 4)
        I = random_instance(rng, B)
        if 500 <= math.prod(len(I.values(x)) for x in I.dom) <= 4000 and len(I.cons) >= 2:
            insts.append((I, B))
            n_large += 1
    print(f"[A] {len(insts)} random instances, {N_LARGE} of them with 500 to 4000 assignments (B in 1..4, up to 6 variables with intervals in "
          f"[0, 5], up to 4 comparisons and 4 further constraints)")
    for idx, (I, B) in enumerate(insts):
        check_A0(I, stats)
        T = translate(I)
        z, zt = Z_brute(I), tandon_sum(T)
        if z != zt:
            fail(f"A1: Z = {z}, Tandon's sum = {zt}")
        stats['A1'] += 1
        stats['assignments'] += math.prod(len(I.values(x)) for x in I.dom)
        stats['nonzero'] += z != 0
        stats['neg'] += any(v < 0 for _, tab in I.cons for v in tab.values())
        stats['small'] += any(len(s) <= 1 for s, _ in I.cons)
        stats['bool'] += 'bot' in I.dom
        if idx < N_A2:
            check_A2(I, T, stats)
        check_A3(I, T, B, stats)
    check_A4(stats)
    for k in ['A0', 'A1', 'A2', 'A3', 'A4']:
        print(f"  {k}: {stats[k]} cases checked")
    print(f"  assignments summed by A1: {stats['assignments']}")
    print(f"  instances with Z != 0: {stats['nonzero']}; with a negative value: {stats['neg']}; "
          f"with a constraint on at most one variable: {stats['small']}; with Boolean variables "
          f"and bot: {stats['bool']}; largest r'/(r+1): {stats['max_size_ratio']:.0f}")
    print("[M] mutations (detected = A1 fails)")
    names = {'M1': 'weight at output 0', 'M2': 'ties merged with >',
             'M3': 'a constraint that is not order-invariant', 'M4': 'strict comparisons as weak',
             'M5': 'no gate for constraints on at most one variable'}
    mrng = random.Random(SEED + 1)
    m3 = []
    while len(m3) < 150:
        B = mrng.randint(1, 4)
        I = random_instance(mrng, B, invariant=False)
        if I is not None and math.prod(len(I.values(x)) for x in I.dom) <= 4000:
            m3.append(I)
    for m in ['M1', 'M2', 'M3', 'M4', 'M5']:
        pool = m3 if m == 'M3' else [I for I, _ in insts[:300]]
        detected = sum(1 for I in pool
                       if Z_brute(I) != tandon_sum(translate(I, None if m == 'M3' else m)))
        print(f"  {m} {names[m]}: detected on {detected} of {len(pool)} instances")
        if detected == 0:
            fail(f"mutation {m} not detected")
    ok = not FAILS
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s"
          + ("" if ok else f" ({len(FAILS)} failures)"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
