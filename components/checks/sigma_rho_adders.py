"""Check for the adder route of cor:sigma-rho in main.tex.

The text after cor:sigma-rho says that its second bound also follows from
thm:components: the condition of every vertex v is written as a circuit of
O(d_G(v)+1) adders and multiplexers, each a constraint on at most five
Boolean variables. This script builds that circuit and tests, on small
random graphs:

1. Every constraint of the circuit has at most five Boolean variables, and
   the numbers of gate variables and of constraints of a vertex v are at
   most 7(d_G(v)+1) (the constant is the one this construction attains;
   the paper states only O(d_G(v)+1)).
2. For every vertex v and every assignment of the variables of N_G[v], the
   sum over all assignments of the gate variables of v of the product of
   the gate constraints of v is 1 if min(|N_G(v) cap U|, k+1) lies in
   sigma_v (if v in U) or rho_v (if v not in U), and 0 otherwise. So the
   gate variables are determined, and the circuit computes the condition.
3. The whole instance (vertex constraints j1^{x_v} j3^{kappa_v x_v}, edge
   constraints j2^{x_u x_v} and the circuits), summed over ALL Boolean
   variables with the weight y^{k(phi)}, has as coefficient of y the
   polynomial sum_U j1^|U| j2^e(U) j3^kappa(U) over the nonempty sets U
   that induce a connected subgraph and meet the conditions; the
   polynomials in j1, j2, j3 are compared exactly, which is what the
   interpolation of the proof of cor:sigma-rho needs.
4. The size S = |X| + L + n of thm:components is O(n+m): the script
   reports the largest ratio S/(n+m).

Construction of the circuit of a vertex v of degree d >= 1: the bits x_u,
u in N_G(v), are summed by a tree of full adders (constraint on a, b, c,
sum, carry) and half adders (constraint on a, b, sum, carry), column by
column, until every weight has at most one bit; this gives the binary
number c = |N_G(v) cap U| with ceil(log2(d+1)) bits. Two multiplexer trees
over these bits, with constant leaves 1[min(c,k+1) in sigma_v] and
1[min(c,k+1) in rho_v], give two bits; a multiplexer on x_v selects one
of them, and a constraint on the selected bit forces it to 1. A vertex of
degree 0 gets one constraint on x_v, as in the proof of cor:sigma-rho.
"""

import itertools
import random
import sys
from collections import defaultdict

random.seed(20261226)


class Circuit:
    def __init__(self):
        self.nvars = 0
        self.cons = []  # (scope tuple, function on tuple of bits -> 0/1)

    def var(self):
        self.nvars += 1
        return self.nvars - 1


MUTATION = None  # set by mutation_tests()


def full_adder(a, b, c, s, co):
    t = a + b + c
    if MUTATION == 'carry':
        return int(s == t % 2 and co == int(t >= 1))
    return int(s == t % 2 and co == t // 2)


def half_adder(a, b, s, co):
    t = a + b
    return int(s == t % 2 and co == t // 2)


def mux(sel, i0, i1, out):
    return int(out == (i1 if sel else i0))


def vertex_circuit(v, nbrs, sigma, rho, k, gate_base, inputs_of):
    """Constraints for the condition of v. Variables: ('x', u) for vertices,
    ('g', v, i) for gate variables. Returns (constraints, number of gate
    variables)."""
    cons = []
    counter = [0]

    def g():
        counter[0] += 1
        return ('g', v, counter[0] - 1)

    d = len(nbrs)
    if d == 0:
        cons.append(((('x', v),), lambda t, s=sigma, r=rho:
                     int((0 in s) if t[0] else (0 in r))))
        return cons, 0
    cols = defaultdict(list)
    cols[0] = [('x', u) for u in nbrs]
    w = 0
    while w in cols or any(x > w for x in cols):
        col = cols[w]
        while len(col) >= 3:
            a, b, c = col.pop(), col.pop(), col.pop()
            s, co = g(), g()
            cons.append(((a, b, c, s, co),
                         lambda t: full_adder(*t)))
            col.append(s)
            cols[w + 1].append(co)
        if len(col) == 2:
            a, b = col.pop(), col.pop()
            s, co = g(), g()
            cons.append(((a, b, s, co), lambda t: half_adder(*t)))
            col.append(s)
            cols[w + 1].append(co)
        w += 1
    nbits = max(cols) + 1
    bits = []  # bit i of the count, or None if constantly 0
    for i in range(nbits):
        assert len(cols[i]) <= 1
        bits.append(cols[i][0] if cols[i] else None)

    def leaf(cnt, which):
        dv = min(cnt, k + 1) if MUTATION != 'cap' else min(cnt, k)
        return int(dv in (sigma if which == 's' else rho))

    def tree(which):
        # Multiplexer tree over the bits, most significant bit at the root.
        # Returns a variable or a constant (0/1).
        def build(level, prefix):
            # level: number of low bits still free; prefix: value of high bits
            if level == 0:
                return leaf(prefix, which)
            b = bits[level - 1]
            lo = build(level - 1, prefix)
            hi = build(level - 1, prefix + (1 << (level - 1)))
            if b is None:
                return lo
            if isinstance(lo, int) and isinstance(hi, int):
                if lo == hi:
                    return lo
                out = g()
                cons.append(((b, out), lambda t, lo=lo, hi=hi:
                             int(t[1] == (hi if t[0] else lo))))
                return out
            out = g()
            if isinstance(lo, int):
                cons.append(((b, hi, out), lambda t, lo=lo:
                             int(t[2] == (t[1] if t[0] else lo))))
            elif isinstance(hi, int):
                cons.append(((b, lo, out), lambda t, hi=hi:
                             int(t[2] == (hi if t[0] else t[1]))))
            else:
                cons.append(((b, lo, hi, out), lambda t: mux(*t)))
            return out
        return build(nbits, 0)

    ts, tr = tree('s'), tree('r')
    xv = ('x', v)
    # final: selected = ts if x_v else tr; force selected = 1
    if isinstance(ts, int) and isinstance(tr, int):
        cons.append(((xv,), lambda t, ts=ts, tr=tr: int((ts if t[0] else tr) == 1)))
    elif isinstance(ts, int):
        cons.append(((xv, tr), lambda t, ts=ts: int((ts if t[0] else t[1]) == 1)))
    elif isinstance(tr, int):
        cons.append(((xv, ts), lambda t, tr=tr: int((t[1] if t[0] else tr) == 1)))
    else:
        out = g()
        cons.append(((xv, tr, ts, out), lambda t: mux(*t)))
        cons.append(((out,), lambda t: int(t[0] == 1)))
    return cons, counter[0]


def sum_over_gates(cons, fixed):
    """Exact sum over all assignments of the gate variables of the product of
    the constraints, with the vertex variables fixed. Backtracking over the
    gate variables in order of first appearance; a branch is cut only when a
    constraint whose scope is fully assigned is 0, so the sum is exact."""
    gvars = []
    seen = set()
    for scope, _ in cons:
        for x in scope:
            if x[0] == 'g' and x not in seen:
                seen.add(x)
                gvars.append(x)
    pos = {x: i for i, x in enumerate(gvars)}
    # constraint becomes checkable after its last gate variable is assigned
    by_last = defaultdict(list)
    for scope, f in cons:
        last = max([pos[x] for x in scope if x[0] == 'g'], default=-1)
        by_last[last].append((scope, f))
    val = dict(fixed)

    def ok(lst):
        for scope, f in lst:
            if not f(tuple(val[x] for x in scope)):
                return False
        return True

    if not ok(by_last[-1]):
        return 0

    def rec(i):
        if i == len(gvars):
            return 1
        tot = 0
        for b in (0, 1):
            val[gvars[i]] = b
            if ok(by_last[i]):
                tot += rec(i + 1)
        del val[gvars[i]]
        return tot

    return rec(0)


def components(n, adj, U):
    U = set(U)
    seen = set()
    k = 0
    for s in U:
        if s in seen:
            continue
        k += 1
        st = [s]
        seen.add(s)
        while st:
            a = st.pop()
            for b in adj[a]:
                if b in U and b not in seen:
                    seen.add(b)
                    st.append(b)
    return k


def random_graph(n, p):
    edges = [(a, b) for a in range(n) for b in range(a + 1, n) if random.random() < p]
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return edges, adj


def main():
    worst_ratio = 0.0
    worst_S = 0.0
    tests = 0
    local_checks = 0
    for trial in range(60):
        n = random.randint(1, 7)
        edges, adj = random_graph(n, random.choice([0.3, 0.5, 0.8, 1.0]))
        m = len(edges)
        k = random.randint(0, 5)
        sigma = {v: {c for c in range(k + 2) if random.random() < 0.6} for v in range(n)}
        rho = {v: {c for c in range(k + 2) if random.random() < 0.6} for v in range(n)}
        if trial % 7 == 0:  # unrestricted rho, as for induced subgraph counts
            rho = {v: set(range(k + 2)) for v in range(n)}
        kappa = {v: random.randint(0, 3) for v in range(n)}
        circ = {}
        nvars_total = n
        width_total = 0
        for v in range(n):
            nb = sorted(adj[v])
            cons, ng = vertex_circuit(v, nb, sigma[v], rho[v], k, 0, None)
            d = len(nb)
            for scope, _ in cons:
                assert len(scope) <= 5, scope
                assert len(set(scope)) == len(scope)
            worst_ratio = max(worst_ratio, ng / (d + 1), len(cons) / (d + 1))
            assert ng <= 7 * (d + 1) and len(cons) <= 7 * (d + 1), (d, ng, len(cons))
            circ[v] = cons
            nvars_total += ng
            width_total += sum(len(s) for s, _ in cons)
            # local check over all assignments of N[v]
            closed = [v] + nb
            for bits in itertools.product((0, 1), repeat=len(closed)):
                fixed = {('x', u): b for u, b in zip(closed, bits)}
                got = sum_over_gates(cons, fixed)
                cnt = sum(bits[1:])
                dv = min(cnt, k + 1)
                want = int(dv in (sigma[v] if bits[0] else rho[v]))
                assert got == want, (v, bits, got, want)
                local_checks += 1
        # width of vertex and edge weight constraints
        width_total += n + 2 * m
        S = nvars_total + width_total + n
        worst_S = max(worst_S, S / (n + m))
        # whole instance: coefficient of y^1 as a polynomial in j1, j2, j3
        lhs = defaultdict(int)
        rhs = defaultdict(int)
        for xs in itertools.product((0, 1), repeat=n):
            U = [v for v in range(n) if xs[v]]
            fixed = {('x', v): xs[v] for v in range(n)}
            prod = 1
            for v in range(n):
                closed = [v] + sorted(adj[v])
                prod *= sum_over_gates(circ[v], {('x', u): xs[u] for u in closed})
                if prod == 0:
                    break
            kk = components(n, adj, U)
            eU = sum(1 for a, b in edges if xs[a] and xs[b])
            mono = (len(U), eU, sum(kappa[v] for v in U))
            if prod and kk == 1:
                lhs[mono] += prod
            ok = (kk == 1 and all(
                min(len(adj[v] & set(U)), k + 1) in (sigma[v] if xs[v] else rho[v])
                for v in range(n)))
            if ok:
                rhs[mono] += 1
        assert dict(lhs) == dict(rhs), (trial, dict(lhs), dict(rhs))
        tests += 1
    print(f"cor:sigma-rho adder route: {tests} graphs, {local_checks} local checks, "
          f"constraints on at most 5 Boolean variables; largest (gate variables or "
          f"constraints)/(d+1) = {worst_ratio:.2f}; largest S/(n+m) = {worst_S:.2f}")
    # degree scaling of the circuit alone, larger degrees
    for d in (8, 16, 32, 64, 100):
        cons, ng = vertex_circuit(0, list(range(1, d + 1)), {1, 2}, {0, 3}, d, 0, None)
        assert all(len(s) <= 5 for s, _ in cons)
        print(f"  degree {d}: {ng} gate variables, {len(cons)} constraints, "
              f"ratio {max(ng, len(cons)) / (d + 1):.2f}")
        assert ng <= 7 * (d + 1) and len(cons) <= 7 * (d + 1)
    # exhaustive check of one circuit of degree 8 against the count
    d = 8
    for trial in range(5):
        k = random.randint(0, 9)
        sg = {c for c in range(k + 2) if random.random() < 0.5}
        rh = {c for c in range(k + 2) if random.random() < 0.5}
        cons, ng = vertex_circuit(0, list(range(1, d + 1)), sg, rh, k, 0, None)
        for bits in itertools.product((0, 1), repeat=d + 1):
            got = sum_over_gates(cons, {('x', u): b for u, b in enumerate(bits)})
            want = int(min(sum(bits[1:]), k + 1) in (sg if bits[0] else rh))
            assert got == want
    print("  degree 8: all 512 assignments of N[v] correct for 5 random (sigma, rho, k)")
    mutation_tests()
    print("ALL PASS")


def local_ok(d, k, sg, rh):
    cons, _ = vertex_circuit(0, list(range(1, d + 1)), sg, rh, k, 0, None)
    for bits in itertools.product((0, 1), repeat=d + 1):
        got = sum_over_gates(cons, {('x', u): b for u, b in enumerate(bits)})
        want = int(min(sum(bits[1:]), k + 1) in (sg if bits[0] else rh))
        if got != want:
            return False
    return True


def mutation_tests():
    """Each deliberate error must make a local check fail."""
    global MUTATION
    for mut, (d, k, sg, rh) in [('carry', (5, 6, {3}, {0})),
                                ('cap', (5, 2, {3}, {3}))]:
        MUTATION = mut
        assert not local_ok(d, k, sg, rh), mut
        MUTATION = None
        assert local_ok(d, k, sg, rh)
    print("  mutations (wrong carry of a full adder, cap k instead of k+1): both detected")


if __name__ == "__main__":
    main()
