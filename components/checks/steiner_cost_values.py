"""Exhaustive checks on small instances.

Checked statement (LaTeX label of main.tex):
  cor:steiner-cost-values   edges in r cost classes E_1,...,E_r with costs
                            w_1 < ... < w_r; G_i keeps the edges of the first
                            i classes; for U with G[U] connected,
                            (a) Kruskal: the least cost of a spanning tree of
                                G[U] is sum_i w_i (a_{i-1} - a_i) with
                                a_0 = |U| and a_i = k(G_i[U]);
                            (b) the least cost (vertex costs plus edge costs)
                                of a tree of G that contains K and meets every
                                set of F equals the minimum, over the nonzero
                                counts N(s, h, a_1, ..., a_r) of the sets U
                                that contain K and meet every set of F, with
                                a_r = 1, of h + sum_i w_i (a_{i-1} - a_i)
                                (a_0 = s); brute force over all edge sets;
                            (c) the text after the corollary: minimising the
                                spanning forest over connecting sets fails for
                                Steiner Forest (the example with cost 7 > 2).

Mutations (run with --mutate), each detected separately: 'conn' drops the
condition a_r = 1; 'shift' uses w_i (a_i - a_{i+1}) (classes off by one).
Usage: python3 -I checks/steiner_cost_values.py [--mutate]
"""
import itertools
import random
import sys

random.seed(20261228)
MUTATE = '--mutate' in sys.argv


def components(vertices, edges):
    vertices = list(vertices)
    parent = {v: v for v in vertices}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in edges:
        if u in parent and v in parent:
            parent[find(u)] = find(v)
    return len({find(v) for v in vertices})


def kruskal(vertices, edges):
    """Least cost of a spanning forest of (vertices, edges), edges (u, v, w)."""
    vertices = set(vertices)
    parent = {v: v for v in vertices}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    total = 0
    for u, v, w in sorted(edges, key=lambda e: e[2]):
        if u in vertices and v in vertices and find(u) != find(v):
            parent[find(u)] = find(v)
            total += w
    return total


def identity(ks, W, mut):
    if mut == 'shift':
        return sum(W[i] * (ks[i + 1] - ks[i + 2]) for i in range(len(W) - 1))
    return sum(W[i] * (ks[i] - ks[i + 1]) for i in range(len(W)))


def run(mut=None):
    bad_kruskal = bad_opt = 0
    cases = 0
    for _ in range(1000):
        n = random.randint(2, 6)
        r = random.randint(1, 3)
        W = sorted(random.sample(range(0, 9), r))
        E = [(u, v, random.choice(W)) for u in range(n) for v in range(u + 1, n)
             if random.random() < 0.6]
        kappa = [random.randint(0, 3) for _ in range(n)]
        K = set(random.sample(range(n), random.randint(0, min(3, n))))
        F = [set(random.sample(range(n), random.randint(1, n)))
             for _ in range(random.randint(0, 2))]
        if not K and not F:
            K = {0}
        cases += 1
        # counts N(s, h, a_1, ..., a_r) over U containing K and meeting F
        N = {}
        for mask in range(1, 1 << n):
            U = [v for v in range(n) if mask >> v & 1]
            Us = set(U)
            if not K <= Us or any(not (Fs & Us) for Fs in F):
                continue
            ks = [len(U)] + [components(U, [(u, v) for u, v, w in E if w <= W[i]])
                             for i in range(r)]
            if ks[-1] == 1:
                if kruskal(U, E) != identity(ks, W, None):
                    bad_kruskal += 1
            key = (len(U), sum(kappa[v] for v in U)) + tuple(ks[1:])
            N[key] = N.get(key, 0) + 1
        best = None
        for key, c in N.items():
            if c == 0 or (mut != 'conn' and key[-1] != 1):
                continue
            s, h = key[0], key[1]
            val = h + identity([s] + list(key[2:]), W, mut)
            best = val if best is None or val < best else best
        # brute force over trees: edge sets A with (V(A), A) connected,
        # and single vertices
        opt = None
        for v in range(n):
            if K <= {v} and all(v in Fs for Fs in F):
                opt = kappa[v] if opt is None else min(opt, kappa[v])
        for mask in range(1, 1 << len(E)):
            A = [E[i] for i in range(len(E)) if mask >> i & 1]
            Vs = {x for e in A for x in e[:2]}
            if not K <= Vs or any(not (Fs & Vs) for Fs in F):
                continue
            if components(Vs, [(u, v) for u, v, _ in A]) != 1:
                continue
            c = sum(kappa[v] for v in Vs) + sum(w for *_, w in A)
            opt = c if opt is None or c < opt else opt
        if opt != best:
            bad_opt += 1
    # (c) Steiner Forest example: pairs {a,b}, {c,d}; ab, cd cost 1, bc cost 5
    a, b, c, d = range(4)
    E = [(a, b, 1), (c, d, 1), (b, c, 5)]
    msf = []
    for mask in range(1 << 4):
        U = {v for v in range(4) if mask >> v & 1}
        if {a, b, c, d} <= U:
            msf.append(kruskal(U, E))
    example_ok = min(msf) == 7
    return cases, bad_kruskal, bad_opt, example_ok


if __name__ == "__main__":
    if not MUTATE:
        cases, bk, bo, ex = run()
        print(f"(a) Kruskal identity: {bk} failures; (b) optimum: {cases} cases, "
              f"{bo} failures; (c) Steiner Forest example: {'OK' if ex else 'FAIL'}")
        ok = bk == 0 and bo == 0 and ex
        print("ALL PASS" if ok else "FAIL")
        sys.exit(0 if ok else 1)
    detected = True
    for mut in ('conn', 'shift'):
        random.seed(20261228)
        _, _, bo, _ = run(mut)
        print(f"mutation {mut}: {bo} failures of (b)")
        detected &= bo > 0
    print("ALL MUTATIONS DETECTED" if detected else "MUTATION NOT DETECTED")
    sys.exit(0 if detected else 1)
