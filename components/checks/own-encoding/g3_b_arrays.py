"""Check G3b: enc:paths (prepared arrays) and the routing of instructions.

Random final arc sets G_0 on n <= 9 tasks (undirected distances), h in
{1, 2, 3}, c = floor(h/2), t_i = 1, and random records with the structure
that enc:paths uses (and that (D1), (D3), (D7) and the ball domains of
tab:enc-record give every record of R_b, true or false): at level i, every
task of V_i has an owner own_i(v) in Ball_{4^i}(v) cap V_i or none; a task is
selected exactly if it owns more than t_i tasks (ownerships of other owners
are dropped); an unselected task may have a threshold thr_i(u), an owner of
level i in Ball_{2*4^i}(u); V_{i+1} is the set of selected tasks; fields of
level i are absent outside V_i.

(1) For every task and side, all values of its array segments in their
domains (first segment: entries of level 1..c, each null or a task of
Ball_{4^j}; second segment: absent, or entries of level c+1..h) are
enumerated, and the checks (P1)-(P4) are applied; the checks decouple by
segment, so the number of passing array fields is the product of the
per-segment counts. It must be 1, with the head and tail paths of
enc:def-paths (second segments started at level c).
(2) Routing: for every position (u0, v0) of G_0, every side and every level
j whose home tl_j(u0) / hd_j(v0) is not null, the instruction is sent along
base, array or junction + second-segment array links as in the Routing
paragraph; it must arrive at its home over at most three links, every
junction target must lie in V_c, and every entry of level j must lie at
distance < 4^j from its segment start. The number of junction senders into
a task is at most |Ball_{4^c}|.
Mutation: (P2) dropped (nulls not persistent); the count then exceeds 1.
Run: python3 -I g3_b_arrays.py
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

NULL = None


def rand_graph(rng, n):
    E = set()
    for _ in range(rng.randint(n - 1, 2 * n)):
        a, b = rng.sample(range(n), 2)
        E.add((a, b))
    return sorted(E)


def distances(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E:
        adj[a].add(b)
        adj[b].add(a)
    INF = 10 ** 9
    d = [[INF] * n for _ in range(n)]
    for s in range(n):
        d[s][s] = 0
        fr = [s]
        while fr:
            nf = []
            for x in fr:
                for y in adj[x]:
                    if d[s][y] == INF:
                        d[s][y] = d[s][x] + 1
                        nf.append(y)
            fr = nf
    return d


def ball(d, v, rad):
    return [x for x in range(len(d)) if d[v][x] <= rad]


def rand_record(rng, n, d, h):
    V = [set(range(n))]
    own, sel, thr = [], [], []
    for i in range(h):
        Vi = V[i]
        o = {}
        hubs = {x for x in Vi if rng.random() < 0.4}
        for v in Vi:
            cands = [x for x in ball(d, v, 4 ** i) if x in hubs and x != v]
            if cands and rng.random() < 0.85:
                o[v] = rng.choice(cands)
        cnt = {}
        for v, u in o.items():
            cnt[u] = cnt.get(u, 0) + 1
        s = {u: int(cnt.get(u, 0) > 1) for u in Vi}
        o = {v: u for v, u in o.items() if s[u] == 1}
        owners = set(o.values())
        tr = {}
        for u in Vi:
            if s[u] == 0:
                cands = [x for x in ball(d, u, 2 * 4 ** i) if x in owners]
                if cands and rng.random() < 0.7:
                    tr[u] = rng.choice(cands)
        own.append(o)
        sel.append(s)
        thr.append(tr)
        V.append({u for u in Vi if s[u] == 1})
    return V, own, sel, thr


def step(side, j, x, rec):
    """Entry of level j+1 from the entry x of level j (null if a field is missing)."""
    V, own, sel, thr = rec
    if x is NULL or x not in V[j]:
        return NULL
    if side == "hd":
        return own[j].get(x, NULL)
    return x if sel[j][x] == 1 else thr[j].get(x, NULL)


def path(side, v, j0, h, rec):
    out = {j0: v}
    for j in range(j0, h):
        out[j + 1] = step(side, j, out[j], rec)
    return out


def segment_count(side, v, lo, hi, rec, d, no_persist=False):
    """Count values (a_{lo+1}, ..., a_hi) passing (P1)-(P3), with a_lo = v."""
    doms = []
    for j in range(lo + 1, hi + 1):
        doms.append([NULL] + ball(d, v, 4 ** j))
    cnt, sol = 0, None
    for vals in itertools.product(*doms):
        a = {lo: v}
        for k, j in enumerate(range(lo + 1, hi + 1)):
            a[j] = vals[k]
        ok = True
        for j in range(lo, hi):
            if a[j] is NULL:
                if not no_persist and a[j + 1] is not NULL:  # (P2)
                    ok = False
                    break
                continue
            if a[j + 1] != step(side, j, a[j], rec):  # (P1) for j = lo, (P3) else
                ok = False
                break
        if ok:
            cnt += 1
            sol = a
    return cnt, sol


def run(ntrials, seed, no_persist=False, stop=False):
    rng = random.Random(seed)
    st = {"records": 0, "segments": 0, "fail": 0, "routes": 0, "nonnull_deep": 0, "Vc_nonempty": 0}
    for _ in range(ntrials):
        n = rng.randint(3, 9)
        E = rand_graph(rng, n)
        d = distances(n, E)
        h = rng.choice([1, 2, 3])
        c = h // 2
        rec = rand_record(rng, n, d, h)
        V = rec[0]
        st["records"] += 1
        st["Vc_nonempty"] += bool(V[c]) and c >= 1
        arr = {}
        for v in range(n):
            for side in ("hd", "tl"):
                cnt, sol = segment_count(side, v, 0, c, rec, d, no_persist)
                st["segments"] += 1
                truth = path(side, v, 0, c, rec)
                if cnt != 1 or sol != truth:
                    st["fail"] += 1
                    if stop:
                        return st
                arr[(side, v, "first")] = truth
                # second segment: (P4) makes it present exactly at V_c
                if v in V[c]:
                    cnt2, sol2 = segment_count(side, v, c, h, rec, d, no_persist)
                    truth2 = path(side, v, c, h, rec)
                    if cnt2 != 1 or sol2 != truth2:
                        st["fail"] += 1
                        if stop:
                            return st
                    arr[(side, v, "second")] = truth2
        # every entry within distance < 4^j of its start
        for (side, v, seg), a in arr.items():
            for j, x in a.items():
                if x is not NULL:
                    assert d[v][x] < 4 ** j, (side, v, j)
        # routing
        senders = {}
        for (u0, v0) in E:
            for side, base in (("tl", u0), ("hd", v0)):
                full = path(side, base, 0, h, rec)
                for j in range(h + 1):
                    home = full[j]
                    if home is NULL:
                        continue
                    links, cur = 1, base  # base link to the base task
                    if 1 <= j <= c:
                        tgt = arr[(side, cur, "first")][j]
                        links += tgt != cur
                        cur = tgt
                    elif j > c:
                        w = arr[(side, cur, "first")][c] if c >= 1 else cur
                        assert w is not NULL and w in V[c], "junction target not in V_c"
                        if w != cur:
                            links += 1
                            senders.setdefault(w, set()).add(cur)
                        tgt = arr[(side, w, "second")][j]
                        links += tgt != w
                        cur = tgt
                        st["nonnull_deep"] += 1
                    st["routes"] += 1
                    if cur != home or links > 3:
                        st["fail"] += 1
                        if stop:
                            return st
        for w, S in senders.items():
            assert len(S) <= len(ball(d, w, 4 ** c))
    return st


if __name__ == "__main__":
    s = run(400, 5)
    print("G3b arrays and routing:", s)
    assert s["fail"] == 0 and s["nonnull_deep"] > 0 and s["Vc_nonempty"] > 0, "G3b FAILED"
    sm = run(400, 5, no_persist=True, stop=True)
    print("  mutation (nulls not persistent):", sm)
    assert sm["fail"] > 0, "mutation not detected"
    print("G3b: all checks passed; mutation detected")
