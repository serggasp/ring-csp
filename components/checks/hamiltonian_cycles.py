"""Exhaustive checks on small instances.

Checked text (after thm:arc-sets in main.tex):
  (a) for a directed graph H with n >= 2 vertices, loops and parallel arcs
      allowed, and arc costs, the arc sets A with |A| = n for which (V(H), A)
      is strongly connected (thm:arc-sets (ii) with s = n) are exactly the
      arc sets of the directed Hamiltonian cycles of H, with the same costs;
      compared, for every cost h, with the Hamiltonian cycles enumerated
      from cyclic vertex orders and a choice of arc for every step;
  (b) Hamiltonian paths: adding a vertex z with arcs of cost 0 from z to
      every vertex and from every vertex to z gives a bijection, preserving
      costs, between the Hamiltonian paths of H (n >= 1) and the
      Hamiltonian cycles of the new graph.

Mutations (each must be detected): 'size' uses |A| = n + 1; 'covers' replaces
strong connectivity by "every vertex has in- and outdegree 1" (cycle covers).
Usage: python3 -I checks/hamiltonian_cycles.py
"""
import itertools
import random
import sys

rng = random.Random(20261228)


def strongly_connected(n, A):
    def reach(src, rev):
        seen, stack = {src}, [src]
        while stack:
            u = stack.pop()
            for a, b in A:
                x, y = (b, a) if rev else (a, b)
                if x == u and y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen
    return len(reach(0, False)) == n and len(reach(0, True)) == n


def strong_sets_by_cost(n, arcs, size, mutate=None):
    """arcs: list of (u, v, cost); counts arc sets (index sets) by cost."""
    out = {}
    for idx in itertools.combinations(range(len(arcs)), size):
        A = [(arcs[i][0], arcs[i][1]) for i in idx]
        if mutate == 'covers':
            ok = all(sum(1 for a, _ in A if a == v) == 1 and
                     sum(1 for _, b in A if b == v) == 1 for v in range(n))
        else:
            ok = strongly_connected(n, A)
        if ok:
            h = sum(arcs[i][2] for i in idx)
            out[h] = out.get(h, 0) + 1
    return out


def hamiltonian_cycles_by_cost(n, arcs):
    """Directed Hamiltonian cycles as arc sets, from cyclic orders starting at 0."""
    out = {}
    if n == 1:
        return out
    for perm in itertools.permutations(range(1, n)):
        order = (0,) + perm
        steps = [(order[i], order[(i + 1) % n]) for i in range(n)]
        choices = [[j for j, (u, v, _) in enumerate(arcs) if (u, v) == st] for st in steps]
        for pick in itertools.product(*choices):
            h = sum(arcs[j][2] for j in pick)
            out[h] = out.get(h, 0) + 1
    return out


def hamiltonian_paths_by_cost(n, arcs):
    out = {}
    for order in itertools.permutations(range(n)):
        steps = [(order[i], order[i + 1]) for i in range(n - 1)]
        choices = [[j for j, (u, v, _) in enumerate(arcs) if (u, v) == st] for st in steps]
        for pick in itertools.product(*choices):
            h = sum(arcs[j][2] for j in pick)
            out[h] = out.get(h, 0) + 1
    return out


def random_digraph(n):
    arcs = []
    for u in range(n):
        for v in range(n):
            k = rng.choice([0, 0, 1, 1, 1, 2]) if u != v else rng.choice([0, 0, 1])
            arcs += [(u, v, rng.randint(0, 2)) for _ in range(k)]
    return arcs


def main():
    ok = True
    cases_a = [(n, random_digraph(n)) for n in [2, 2, 3, 3, 3, 4, 4, 4, 5] * 25]
    cases_a = [c for c in cases_a if len(c[1]) <= 16]
    fails = sum(1 for n, arcs in cases_a
                if strong_sets_by_cost(n, arcs, n) != hamiltonian_cycles_by_cost(n, arcs))
    nonzero = sum(1 for n, arcs in cases_a if hamiltonian_cycles_by_cost(n, arcs))
    print(f'(a) strong arc sets of size n = Hamiltonian cycles, by cost: '
          f'{len(cases_a)} cases ({nonzero} with a cycle), {fails} failures')
    ok &= fails == 0

    cases_b = [(n, random_digraph(n)) for n in [1, 2, 2, 3, 3, 4] * 20]
    cases_b = [c for c in cases_b if len(c[1]) <= 9]
    fails = 0
    for n, arcs in cases_b:
        z = n
        ext = arcs + [(z, v, 0) for v in range(n)] + [(v, z, 0) for v in range(n)]
        if hamiltonian_paths_by_cost(n, arcs) != strong_sets_by_cost(n + 1, ext, n + 1):
            fails += 1
    print(f'(b) Hamiltonian paths through the added vertex: {len(cases_b)} cases, '
          f'{fails} failures')
    ok &= fails == 0

    for mut in ('size', 'covers'):
        det = 0
        for n, arcs in cases_a[:60]:
            size = n + 1 if mut == 'size' else n
            m = 'covers' if mut == 'covers' else None
            if strong_sets_by_cost(n, arcs, size, m) != hamiltonian_cycles_by_cost(n, arcs):
                det += 1
        print(f'mutation {mut}: detected on {det} of 60 cases')
        ok &= det > 0
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
