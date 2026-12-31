#!/usr/bin/env python3
"""Records of Tandon's construction for a fixed graph (item it:T-records of the proof of
lem:tandon-queries in main.tex), tested by enumeration.  For the README only: no statement of
the paper rests on this script.

Source: Tandon, arXiv:2612.36006 (https://arxiv.org/abs/2612.36006), Sec. 2.1 ("One tree counts
the labelings") and Sec. 4.6 ("A fixed graph").  Adapted from the script tutte_kruskal.py of
pull request 100 (one digit, no pins), which tests his corollary on the Tutte polynomial; here
with D digits and pins.

Model (route for a fixed graph): tasks 0..n-1 with values in {0,...,2^D-1} (q = 2^D, so the
bound fields of his records are not needed), and a fixed list of pair edges (u, v); the
allowed interval of every task is the whole grid (no unary terms), and there is no circuit.  Every task
is a path of copies (an anchor, one port per incident pair edge, one per incident dummy edge),
joined by copy edges of weight D+2; a dummy path of weight 0 joins consecutive tasks.  Digits
are numbered 1..D from the most significant.  A record gives every pair edge e = (u, v) either
"equal" (weight D+1, no pins) or its first differing digit j (weight j) and the bit b of u
there (v has 1-b): the pins.  An assignment a extends a record if every pair edge has this
field at a.  Priorities: by weight, ties by identifier.  The Kruskal tree takes the edges in
descending priority that join two components.  F counts, over the digits j, the components of
the edges of weight > j that carry no pin; pins conflict if a component has pins 0 and 1.

What is tested, for every record of the fields above (also records that no assignment
extends):
  R1  every assignment extends exactly one record, its own: at every edge exactly one field
      holds;
  R2  the number of assignments that extend a record is 0 if its pins conflict and 2^F
      otherwise, with the components, pins and F read from the Kruskal tree alone (its edges of
      weight > j at digit j); the conflict flag and F agree with those read from all edges of
      the graph;
  R3  among the spanning trees of the copy graph that contain every copy edge, exactly one
      passes the tree tests (equation (3) of his Sec. 2.1: for every non-tree edge uv, u and v
      are joined by the tree edges of higher priority), and it is the Kruskal tree (all records
      for graphs with at most 3 pair edges, a sample of 100 records per graph otherwise);
  R4  the outcome <, = or > of every pair test (u, v) is a function of the field of the edge:
      = for "equal", < for b = 0, > for b = 1.
Graphs: all simple graphs on at most 3 tasks and 12 random graphs on 4 tasks with 3 to 5 edges,
each edge with a random orientation; D = 1, 2, 3.
Mutations, each of which must be detected (by R2 or R3):
  M1  the components at digit j taken over the edges of weight >= j (pins counted as free);
  M2  the Kruskal tree built in ascending priority.

Run:  python3 -I checks/kruskal_records.py   (about 5 seconds).
Prints a final line "[result] PASS ..." or "[result] FAIL ...".
"""
import itertools
import random
import sys
import time

FAILS = []


def fail(msg):
    FAILS.append(msg)
    if len(FAILS) <= 10:
        print("  FAIL:", msg)


class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def f(self, a):
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]
            a = self.p[a]
        return a

    def u(self, a, b):
        a, b = self.f(a), self.f(b)
        if a == b:
            return False
        self.p[a] = b
        return True


def copy_graph(n, edges):
    """Copies, copy edges and the other edges (pair and dummy) between ports."""
    cid, port, copy_edges = 0, {}, []
    dummy = [(i, i + 1) for i in range(n - 1)]
    for v in range(n):
        slots = [('anchor', v)] + [('g', i) for i, e in enumerate(edges) if v in e] \
            + [('d', i) for i, e in enumerate(dummy) if v in e]
        ids = []
        for s in slots:
            port[(v,) + s] = cid
            ids.append(cid)
            cid += 1
        copy_edges += [(ids[j], ids[j + 1]) for j in range(len(ids) - 1)]
    anchor = [port[(v, 'anchor', v)] for v in range(n)]
    pair = [(port[(u, 'g', i)], port[(v, 'g', i)]) for i, (u, v) in enumerate(edges)]
    dum = [(port[(u, 'd', i)], port[(v, 'd', i)]) for i, (u, v) in enumerate(dummy)]
    return cid, copy_edges, pair, dum, anchor


def bit(x, j, D):
    """Digit j (1 = most significant) of x in D binary digits."""
    return (x >> (D - j)) & 1


def field(xu, xv, D):
    for j in range(1, D + 1):
        if bit(xu, j, D) != bit(xv, j, D):
            return (j, bit(xu, j, D))
    return 'eq'


def all_edges(N, copy_edges, pair, dum, rec, D):
    """(a, b, weight, identifier) for all edges under the record rec."""
    es = [(a, b, D + 2, ('c', j)) for j, (a, b) in enumerate(copy_edges)]
    es += [(a, b, D + 1 if rec[i] == 'eq' else rec[i][0], ('g', i)) for i, (a, b) in enumerate(pair)]
    es += [(a, b, 0, ('d', i)) for i, (a, b) in enumerate(dum)]
    order = sorted(range(len(es)), key=lambda k: (es[k][2], str(es[k][3])))
    prio = {k: r for r, k in enumerate(order)}
    return es, prio


def kruskal(N, es, prio, mutation=None):
    d = DSU(N)
    T = set()
    for k in sorted(range(len(es)), key=lambda k: prio[k] if mutation == 'M2' else -prio[k]):
        if d.u(es[k][0], es[k][1]):
            T.add(k)
    return T


def pins_and_F(N, es, idx, pair, rec, D, mutation=None):
    """Conflict flag and F from the edges idx (of weight > j at digit j)."""
    F = 0
    for j in range(1, D + 1):
        d = DSU(N)
        for k in idx:
            if es[k][2] > j or (mutation == 'M1' and es[k][2] == j):
                d.u(es[k][0], es[k][1])
        pin = {}
        for i, (a, b) in enumerate(pair):
            if rec[i] != 'eq' and rec[i][0] == j:
                for c, val in ((a, rec[i][1]), (b, 1 - rec[i][1])):
                    r = d.f(c)
                    if pin.setdefault(r, val) != val:
                        return True, None
        roots = {d.f(c) for c in range(N)}
        F += len(roots - set(pin))
    return False, F


def check(n, edges, D, sample_r3, rng, stats, mutation=None):
    N, copy_edges, pair, dum, anchor = copy_graph(n, edges)
    m = len(edges)
    fields = ['eq'] + [(j, b) for j in range(1, D + 1) for b in (0, 1)]
    count = {}
    for a in itertools.product(range(2 ** D), repeat=n):
        rec = tuple(field(a[u], a[v], D) for u, v in edges)
        count[rec] = count.get(rec, 0) + 1
        # R1: a extends a record exactly if every edge has its own field, and exactly one
        # field of every edge holds at a
        for i, (u, v) in enumerate(edges):
            holds = [f for f in fields
                     if ((a[u] == a[v]) if f == 'eq' else
                         (all(bit(a[u], t, D) == bit(a[v], t, D) for t in range(1, f[0]))
                          and bit(a[u], f[0], D) == f[1] and bit(a[v], f[0], D) == 1 - f[1]))]
            if holds != [rec[i]]:
                fail(f"R1: assignment {a}, edge {i}: fields {holds}")
        # R4: outcomes of the pair tests are functions of the fields
        for i, (u, v) in enumerate(edges):
            o = '=' if a[u] == a[v] else ('<' if a[u] < a[v] else '>')
            want = '=' if rec[i] == 'eq' else ('<' if rec[i][1] == 0 else '>')
            if o != want:
                fail(f"R4: outcome {o}, field {rec[i]}")
        stats['R1'] += 1
    records = list(itertools.product(fields, repeat=m))
    r3_set = set(records) if m <= 3 else set(rng.sample(records, min(sample_r3, len(records))))
    other = None
    for rec in records:
        es, prio = all_edges(N, copy_edges, pair, dum, rec, D)
        T = kruskal(N, es, prio, mutation)
        conflict, F = pins_and_F(N, es, T, pair, rec, D, mutation)
        conflict_g, F_g = pins_and_F(N, es, range(len(es)), pair, rec, D)
        want = 0 if conflict else 2 ** F
        if (conflict, F) != (conflict_g, F_g) or count.get(rec, 0) != want:
            if mutation:
                return False
            fail(f"R2: {count.get(rec, 0)} assignments extend {rec}, expected {want}; "
                 f"tree {conflict, F}, graph {conflict_g, F_g}")
        stats['R2'] += 1
        stats['false'] += count.get(rec, 0) == 0
        if rec in r3_set:
            copy_idx = [k for k in range(len(es)) if es[k][3][0] == 'c']
            if other is None:
                other = [k for k in range(len(es)) if es[k][3][0] != 'c']
            passing = []
            for choice in itertools.combinations(other, (N - 1) - len(copy_idx)):
                Tc = set(copy_idx) | set(choice)
                d = DSU(N)
                if sum(d.u(es[k][0], es[k][1]) for k in Tc) != N - 1:
                    continue
                ok = True
                for e in range(len(es)):
                    if e in Tc:
                        continue
                    d2 = DSU(N)
                    for k in Tc:
                        if prio[k] > prio[e]:
                            d2.u(es[k][0], es[k][1])
                    if d2.f(es[e][0]) != d2.f(es[e][1]):
                        ok = False
                        break
                if ok:
                    passing.append(Tc)
            if passing != [T]:
                if mutation:
                    return False
                fail(f"R3: {len(passing)} trees pass the tree tests for {rec}")
            stats['R3'] += 1
    return True


def main():
    t0 = time.time()
    rng = random.Random(20261227)
    stats = {'R1': 0, 'R2': 0, 'R3': 0, 'false': 0}
    graphs = []
    for n in range(1, 4):
        pairs = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            es = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            # orient each edge at random: records depend on the order of u and v
            graphs.append((n, [e if rng.random() < 0.5 else (e[1], e[0]) for e in es]))
    pairs4 = list(itertools.combinations(range(4), 2))
    for _ in range(12):
        es = rng.sample(pairs4, rng.randint(3, 5))
        graphs.append((4, [e if rng.random() < 0.5 else (e[1], e[0]) for e in es]))
    runs = 0
    for n, edges in graphs:
        for D in (1, 2, 3):
            check(n, edges, D, 100, rng, stats)
            runs += 1
    print(f"[R] {len(graphs)} graphs, {runs} (graph, D) pairs")
    print(f"  R1, R4: {stats['R1']} assignments; R2: {stats['R2']} records, {stats['false']} of "
          f"them extended by no assignment; R3: {stats['R3']} records")
    print("[M] mutations (detected = R2 or R3 fails on some graph)")
    names = {'M1': 'components at digit j taken over the edges of weight >= j',
             'M2': 'Kruskal tree built in ascending priority'}
    for mname in ('M1', 'M2'):
        mstats = dict.fromkeys(stats, 0)
        detected = sum(1 for n, edges in graphs for D in (1, 2)
                       if not check(n, edges, D, 10, random.Random(1), mstats, mname))
        print(f"  {mname} {names[mname]}: detected on {detected} (graph, D) pairs")
        if detected == 0:
            fail(f"mutation {mname} not detected")
    ok = not FAILS
    print(f"[result] {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f} s"
          + ("" if ok else f" ({len(FAILS)} failures)"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
