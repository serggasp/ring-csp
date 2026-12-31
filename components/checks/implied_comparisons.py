#!/usr/bin/env python3
"""Check of rem:implied-comparisons in main.tex (comparisons replaced by a reduced set).

Written for the paper.  For a set H of comparisons a(x) <= a(x') or a(x) < a(x') on n variables,
D has an arc x -> x' per comparison (strict for <); D* contracts the strongly connected
components, with an arc A -> B (A != B) strict if some arc of D from A to B is strict.  An arc
(A, B) of D* is implied if D* has a path A -> B with at least two arcs, containing a strict arc
if (A, B) is strict.  If a component contains a strict arc, nothing satisfies H; otherwise H' =
a cycle of non-strict comparisons through every component with k >= 2 variables, plus one
comparison of H (strict if (A, B) is) for every arc of D* that is not implied.

What is tested (a pass is evidence at these sizes, not a proof):
  I1  if a component contains a strict arc, no assignment in {0,...,q-1}^n satisfies H;
  I2  otherwise H and H' are satisfied by the same assignments in {0,...,q-1}^n;
  I3  |H'| <= n + m_red(H), and every comparison of H' outside the cycles belongs to H;
  I4  for strict-only H on an acyclic graph, the non-implied arcs are the transitive reduction
      (arcs (u, v) with no other u-v path), as used after cor:fas.
Mutations, each of which must be detected by I2 on some instance:
  M1  a strict arc counts as implied by any path of length >= 2 (strictness ignored);
  M2  the cycle of a component is replaced by a path (last comparison dropped).
"""
import itertools
import random
import sys
import time


def sccs(n, arcs):
    adj = {v: set() for v in range(n)}
    for x, y, _ in arcs:
        adj[x].add(y)
    reach = [set() for _ in range(n)]
    for v in range(n):
        stack, seen = [v], {v}
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        reach[v] = seen
    comp = {}
    comps = []
    for v in range(n):
        if v in comp:
            continue
        c = sorted(u for u in range(n) if u in reach[v] and v in reach[u])
        for u in c:
            comp[u] = len(comps)
        comps.append(c)
    return comp, comps


def reduce(n, H, mut=None):
    comp, comps = sccs(n, H)
    for x, y, s in H:
        if s and comp[x] == comp[y]:
            return None, None
    star = {}  # (A, B) -> (strict, witness comparison)
    for x, y, s in H:
        A, B = comp[x], comp[y]
        if A == B:
            continue
        if (A, B) not in star or (s and not star[(A, B)][0]):
            star[(A, B)] = (s, (x, y, s))
    k = len(comps)
    out = {A: [B for (A2, B) in star if A2 == A] for A in range(k)}

    def implied(A, B, strict):
        # path A -> ... -> B with >= 2 arcs, containing a strict arc if strict
        # states: (node, number of arcs capped at 2, has strict)
        start = (A, 0, False)
        seen = {start}
        stack = [start]
        while stack:
            u, l, hs = stack.pop()
            for w in out[u]:
                if (u, w) == (A, B) and l == 0:
                    continue  # the arc itself is a path of length 1; skip as first arc to B
                st = (w, min(l + 1, 2), hs or star[(u, w)][0])
                if st[0] == B and st[1] >= 2 and (st[2] or not strict or mut == 'M1'):
                    return True
                if st not in seen:
                    seen.add(st)
                    stack.append(st)
        return False

    Hp = []
    for c in comps:
        if len(c) >= 2:
            for i in range(len(c)):
                if mut == 'M2' and i == len(c) - 1:
                    continue
                Hp.append((c[i], c[(i + 1) % len(c)], False))
    nonimplied = []
    for (A, B), (s, wit) in star.items():
        if not implied(A, B, s):
            Hp.append(wit)
            nonimplied.append((A, B))
    return Hp, nonimplied


def sat(a, H):
    return all((a[x] < a[y]) if s else (a[x] <= a[y]) for x, y, s in H)


def main():
    t0 = time.time()
    rng = random.Random(20261228)
    fails = 0
    cases = 3000
    unsat_cases = 0
    for _ in range(cases):
        n = rng.randint(1, 5)
        q = rng.randint(1, 4)
        H = [(rng.randrange(n), rng.randrange(n), rng.random() < 0.4)
             for _ in range(rng.randint(0, 9))]
        Hp, nonimp = reduce(n, H)
        assigns = list(itertools.product(range(q), repeat=n))
        if Hp is None:
            unsat_cases += 1
            if any(sat(a, H) for a in assigns):
                fails += 1
                print('I1 FAIL', n, H)
            continue
        for a in assigns:
            if sat(a, H) != sat(a, Hp):
                fails += 1
                print('I2 FAIL', n, H, a)
                break
        cyc = sum(len(c) for c in sccs(n, H)[1] if len(c) >= 2)
        if len(Hp) > n + len(nonimp) or len(Hp) - cyc != len(nonimp):
            fails += 1
            print('I3 FAIL', n, H)
        if any(h not in H for h in Hp[cyc:]):
            fails += 1
            print('I3 FAIL (not in H)', n, H)
    # I4: strict-only acyclic
    i4 = 0
    for _ in range(500):
        n = rng.randint(1, 7)
        perm = list(range(n))
        rng.shuffle(perm)
        H = []
        for _ in range(rng.randint(0, 12)):
            i, j = sorted(rng.sample(range(n), 2)) if n >= 2 else (0, 0)
            if i != j:
                H.append((perm[i], perm[j], True))
        Hp, nonimp = reduce(n, H)
        arcs = {(x, y) for x, y, _ in H}

        def other_path(u, v):
            stack, seen = [w for (x, w) in arcs if x == u and w != v], set()
            while stack:
                w = stack.pop()
                if w == v:
                    return True
                if w in seen:
                    continue
                seen.add(w)
                stack.extend(z for (x, z) in arcs if x == w)
            return False
        tr = {(u, v) for (u, v) in arcs if not other_path(u, v)}
        got = {(x, y) for x, y, _ in Hp}
        i4 += 1
        if got != tr:
            fails += 1
            print('I4 FAIL', H, got, tr)
    print(f'I1-I3: {cases} instances ({unsat_cases} unsatisfiable), I4: {i4}; {fails} failures')
    detected = {}
    for mut in ('M1', 'M2'):
        rng = random.Random(5)
        hit = 0
        for _ in range(1500):
            n = rng.randint(1, 5)
            q = 3
            H = [(rng.randrange(n), rng.randrange(n), rng.random() < 0.4)
                 for _ in range(rng.randint(0, 9))]
            Hp, _ = reduce(n, H, mut)
            if Hp is None:
                continue
            if any(sat(a, H) != sat(a, Hp) for a in itertools.product(range(q), repeat=n)):
                hit += 1
        detected[mut] = hit
    print('mutations detected (instances of 1500):', detected)
    ok = fails == 0 and all(v > 0 for v in detected.values())
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
