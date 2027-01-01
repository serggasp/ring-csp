"""Shared helpers for the G1 checks of sec:own-encoding (main.tex) (records).

A fixed exterior branch is modelled by a digraph G0 on tasks 0..n-1 (the
positions), a set Vh of tasks with fixed keys kb[v], and assignments given
by the order of their keys (see Branch.assignments).  The orders
prec_i are by task index (on arcs: tail, then head), which is injective, as
the proofs need injectivity on balls only.  Levels i < h with quotas t[i].

Order records are enumerated exhaustively: every slot of tab:enc-record
takes every value of its domain (a superset: pointers range over all tasks
and None, lists over all sequences of length <= t_i of tasks, certificates
over all sequences of pairs of tasks), and the direct checks (D1)-(D7) are
applied.  The enumeration factorises over tasks and slots where the checks
do; a value is discarded only by a check (or by a consequence of (D5) that
is decided exactly by enumerating every certificate, see valid_certs).
Everything follows the definitions of sec:own-encoding (main.tex) (enc:def-scan,
enc:def-order-record, tab:enc-record, enc:def-paths, enc:def-error); nothing
is taken from the lemmas being checked.
"""
import itertools
import random

NONE = None


class Branch:
    def __init__(self, n, arcs, h, t, Vh, kb, q, mut=frozenset()):
        self.n, self.h, self.t, self.q = n, h, list(t), q
        self.arcs = sorted(set(arcs))
        self.arcset = set(self.arcs)
        self.Vh = frozenset(Vh)
        self.kb = dict(kb)
        self.mut = set(mut)
        adj = {v: set() for v in range(n)}
        for x, y in self.arcs:
            adj[x].add(y)
            adj[y].add(x)
        self.dist = {}
        for s in range(n):
            d = {s: 0}
            fr = [s]
            while fr:
                nx = []
                for x in fr:
                    for y in adj[x]:
                        if y not in d:
                            d[y] = d[x] + 1
                            nx.append(y)
                fr = nx
            self.dist[s] = d

    def inball(self, x, u, rho):
        return x in self.dist[u] and self.dist[u][x] <= rho

    # prec_i: by index; on arcs (tail, head)
    @staticmethod
    def le_task(x, y):
        return x <= y

    @staticmethod
    def arc_key(p):
        return (p[0], p[1])

    # ------------------------------------------------------------ records
    # record = tuple over levels of a tuple over tasks of slots
    # slots = (sel, own, lst, thr, wit, cp (tuple t_i + 1, last = witness),
    #          ct (tuple t_i + 2: index 0 owner slot, 1..t_i list, t_i+1 witness))
    def step(self, rec, i, pair):
        u, v = pair
        L = rec[i]
        sel, own, lst, thr = L[u][0], L[v][1], L[u][2], L[u][3]
        if sel == 1:
            if own is not NONE and own != u:
                return (u, own)
            return None
        if v in lst:
            return None
        if thr is not NONE and own is not NONE and thr != own:
            return (thr, own)
        return None

    def path(self, rec, p, upto=None):
        """generation path of position p: list of pairs (level = index)."""
        top = self.h if upto is None else upto
        out = [p]
        cur = p
        for i in range(top):
            nxt = self.step(rec, i, cur)
            if nxt is None:
                break
            out.append(nxt)
            cur = nxt
        return out

    def G(self, rec, i):
        """G_i(r): pairs visited at level i (needs levels < i of rec)."""
        S = set()
        for p in self.arcs:
            P = self.path(rec, p, upto=i)
            if len(P) == i + 1:
                S.add(P[i])
        return S

    def V(self, rec, i):
        S = set(range(self.n))
        for j in range(i):
            S = {u for u in S if rec[j][u][0] == 1}
        return S

    def cert_valid(self, rec, i, claimed, cert):
        """(D5) for one certificate (sequence of pairs (x_j, y_j), j < i, as tasks)."""
        if cert is NONE:
            return False
        if len(cert) != i:
            return False
        seq = list(cert) + [claimed]
        for j in range(i):
            x, y = seq[j]
            nx, ny = seq[j + 1]
            if not (self.inball(x, nx, 2 * 4 ** j) and self.inball(y, ny, 4 ** j)):
                return False
        if seq[0] not in self.arcset:
            return False
        for j in range(i):
            if self.step(rec, j, seq[j]) != seq[j + 1]:
                return False
        return True

    def all_certs(self, i):
        pairs = [(x, y) for x in range(self.n) for y in range(self.n)]
        return [NONE] + [tuple(c) for c in itertools.product(pairs, repeat=i)]

    def named_origin(self, cert, claimed):
        return cert[0] if cert else claimed

    # ------------------------------------------------------------ enumeration
    def records(self, check_D6=True):
        """All order records passing (D1)-(D7) ((D1)-(D5), (D7) if not check_D6)."""
        out = []
        self._check_D6 = check_D6
        self._rec_level([], out)
        return out

    def _rec_level(self, lower, out):
        i = len(lower)
        if i == self.h:
            rec = tuple(lower)
            if not getattr(self, '_check_D6', True) or self.V(rec, self.h) == set(self.Vh):
                out.append(rec)                                     # (D6)
            return
        pre = tuple(lower) + (None,) * (self.h - i)
        Vi = self.V(pre, i)
        ti = self.t[i]
        allc = self.all_certs(i)
        cache = {}

        def vcerts(pair):
            if pair not in cache:
                cache[pair] = [c for c in allc if self.cert_valid(pre, i, pair, c)]
            return cache[pair]
        n = self.n
        # owners (domain, (D7), and (D5) for the owner claim decided by all certificates)
        own_c = []
        for v in range(n):
            cs = []
            for x in [NONE] + list(range(n)):
                if x is not NONE and not self.inball(x, v, 4 ** i):
                    continue
                if v not in Vi and x is not NONE:
                    continue
                if x is not NONE and not vcerts((x, v)):
                    continue
                cs.append(x)
            own_c.append(cs)
        seqs = [()] + [s for k in range(1, ti + 1) for s in itertools.product(range(n), repeat=k)]
        for own in itertools.product(*own_c):
            cnt = [0] * n
            for v in range(n):
                if own[v] is not NONE:
                    cnt[own[v]] += 1
            sel_c = []
            ok = True
            for u in range(n):
                cs = []
                for s in (0, 1):
                    if u not in Vi and s != 0:
                        continue                                   # (D7)
                    if s == 1 and cnt[u] <= ti and 'no-quota' not in self.mut:
                        continue                                   # (D1)
                    if s == 0 and cnt[u] > 0:
                        continue                                   # (D1) owners selected
                    cs.append(s)
                if not cs:
                    ok = False
                    break
                sel_c.append(cs)
            if not ok:
                continue
            for sel in itertools.product(*sel_c):
                per_task = []
                for u in range(n):
                    ch = self._task_choices(pre, i, u, Vi, own, sel, seqs, allc, vcerts)
                    if not ch:
                        break
                    per_task.append(ch)
                else:
                    for combo in itertools.product(*per_task):
                        L = tuple((sel[u], own[u]) + combo[u] for u in range(n))
                        self._rec_level(lower + [L], out)

    def _task_choices(self, pre, i, u, Vi, own, sel, seqs, allc, vcerts):
        n, ti = self.n, self.t[i]
        res = []
        inV = u in Vi
        for lst in seqs:
            if any(not self.inball(v, u, 4 ** i) for v in lst):
                continue
            if any(lst[k] >= lst[k + 1] for k in range(len(lst) - 1)):
                continue                                            # strictly increasing
            if sel[u] == 1 and lst:
                continue                                            # (D2)
            if not inV and lst:
                continue                                            # (D7)
            if any(not vcerts((u, v)) for v in lst):
                continue                                            # (D5), decided exactly
            for thr in [NONE] + list(range(n)):
                if thr is not NONE and not self.inball(thr, u, 2 * 4 ** i):
                    continue
                for wit in [NONE] + list(range(n)):
                    if wit is not NONE and not self.inball(wit, u, 4 ** i):
                        continue
                    if (thr is NONE) != (wit is NONE):
                        continue                                    # (D3)
                    if sel[u] == 1 and thr is not NONE:
                        continue                                    # (D3)
                    if not inV and thr is not NONE:
                        continue                                    # (D7)
                    if wit is not NONE and wit in lst:
                        continue                                    # (D3)
                    if wit is not NONE and not vcerts((u, wit)):
                        continue                                    # (D5)
                    # copies: each slot over its whole domain, (D4), (D7), and (D3) via cp(u,w)
                    cps = []
                    good = True
                    for k in range(ti + 1):
                        cs = []
                        for x in [NONE] + list(range(n)):
                            if x is not NONE and not self.inball(x, u, 2 * 4 ** i):
                                continue
                            if k < ti:
                                want = own[lst[k]] if k < len(lst) else NONE
                            else:
                                want = own[wit] if wit is not NONE else NONE
                            if not inV and x is not NONE:
                                continue
                            if x != want:
                                continue                            # (D4)
                            if k == ti and wit is not NONE and x != thr:
                                continue                            # (D3)
                            cs.append(x)
                        if not cs:
                            good = False
                            break
                        cps.append(cs)
                    if not good:
                        continue
                    # certificate slots: owner claim at u, list slots, witness
                    claims = []
                    claims.append((own[u], u) if own[u] is not NONE else None)
                    for k in range(ti):
                        claims.append((u, lst[k]) if k < len(lst) else None)
                    claims.append((u, wit) if wit is not NONE else None)
                    cts = []
                    for cl in claims:
                        if cl is None:
                            cs = [NONE]                             # (D5): none exactly if no claim
                        else:
                            cs = vcerts(cl)
                        if not inV:
                            cs = [c for c in cs if c is NONE]       # (D7)
                        if not cs:
                            good = False
                            break
                        cts.append(cs)
                    if not good:
                        continue
                    for cpv in itertools.product(*cps):
                        for ctv in itertools.product(*cts):
                            res.append((lst, thr, wit, tuple(cpv), tuple(ctv)))
        return res

    # ------------------------------------------------------------ error word
    def claims_on(self, rec, i, pair):
        """named origins of the positive claims of level i equal to pair."""
        u, v = pair
        L = rec[i]
        out = []
        if L[v][1] == u:
            out.append(self.named_origin(L[v][6][0], pair))
        if v in L[u][2]:
            k = L[u][2].index(v)
            out.append(self.named_origin(L[u][6][1 + k], pair))
        if L[u][4] == v:
            out.append(self.named_origin(L[u][6][self.t[i] + 1], pair))
        return out

    def zbit(self, rec, p):
        P = self.path(rec, p)
        for i, (u, v) in enumerate(P):
            if i == self.h:
                if not self.kb[u] < self.kb[v]:
                    return 1                                        # (Z4)
                continue
            L = rec[i]
            sel, own, lst, thr, wit = L[u][0], L[v][1], L[u][2], L[u][3], L[u][4]
            if sel == 1 and own is NONE:
                return 1                                            # (Z1)
            if sel == 0 and v not in lst:
                if thr is NONE or own is NONE:
                    return 1                                        # (Z2)
                if 'no-wit-clause' not in self.mut and own == thr and not wit <= v:
                    return 1                                        # (Z2) witness clause
            if 'no-Z3' not in self.mut:
                for o in self.claims_on(rec, i, (u, v)):
                    if not self.arc_key(o) <= self.arc_key(p):
                        return 1                                    # (Z3)
        return 0

    def zword(self, rec):
        return tuple(self.zbit(rec, p) for p in self.arcs)

    def retained(self, rec):
        out = []
        for i in range(self.h):
            L = rec[i]
            for v in range(self.n):
                if L[v][1] is not NONE:
                    out.append((L[v][1], v))
            for u in range(self.n):
                for v in L[u][2]:
                    out.append((u, v))
                    if L[v][1] is not NONE and 'no-guards' not in self.mut:
                        out.append((L[v][1], u))
                if L[u][3] is not NONE:
                    out.append((u, L[u][3]))
        return out

    # ------------------------------------------------------------ assignments, scan
    def assignments(self):
        """Only the order of the keys matters for every predicate used (arcs,
        retained arcs, the scan), and the keys of the tasks outside Vh range
        over a whole key interval; so an assignment is modelled by a linear
        order of the tasks (key = rank) in which the tasks of Vh appear in the
        order of their fixed keys kb.  Every such order is realised by keys in
        the intervals I^b once the intervals are long enough."""
        vh = sorted(self.Vh, key=lambda v: self.kb[v])
        for perm in itertools.permutations(range(self.n)):
            pos = [0] * self.n
            for k, v in enumerate(perm):
                pos[v] = k
            if all(pos[vh[k]] < pos[vh[k + 1]] for k in range(len(vh) - 1)):
                yield tuple(pos)

    def scan(self, key):
        """the scan record sc(a) of enc:def-scan, or None if V_h != Vh."""
        n = self.n
        Vi = set(range(n))
        Gi = set(self.arcs)
        rec = []
        for i in range(self.h):
            ti = self.t[i]
            own = [NONE] * n
            sel = [0] * n
            lst = [()] * n
            thr = [NONE] * n
            wit = [NONE] * n
            C = set()
            for u in sorted(Vi, key=lambda x: -key[x]):
                T = {v for (x, v) in Gi if x == u}
                new = T - C
                if len(new) > ti:
                    sel[u] = 1
                    for v in new:
                        own[v] = u
                    C |= new
                else:
                    lst[u] = tuple(sorted(new))
                    skip = T & C
                    if skip:
                        thr[u] = min({own[v] for v in skip}, key=lambda x: key[x])
                        wit[u] = min(v for v in skip if own[v] == thr[u])
            G2 = set()
            for (u, v) in Gi:
                if sel[u]:
                    if own[v] != u:
                        G2.add((u, own[v]))
                elif v not in lst[u]:
                    if own[v] != thr[u]:
                        G2.add((thr[u], own[v]))
            L = []
            for u in range(n):
                cp = tuple([own[lst[u][k]] if k < len(lst[u]) else NONE for k in range(ti)]
                           + [own[wit[u]] if wit[u] is not NONE else NONE])
                L.append([sel[u], own[u], lst[u], thr[u], wit[u], cp, None])
            rec.append(L)
            Vi = {u for u in Vi if sel[u]}
            Gi = G2
        if Vi != set(self.Vh):
            return None
        # certificates of least origins (generation paths read only the semantic slots)
        tmp = tuple(tuple(tuple(s) for s in L) for L in rec)
        paths = {p: self.path(tmp, p) for p in self.arcs}
        out = []
        for i in range(self.h):
            ti = self.t[i]
            Lo = []
            for u in range(n):
                s = rec[i][u]
                claims = [(s[1], u) if s[1] is not NONE else None]
                claims += [(u, s[2][k]) if k < len(s[2]) else None for k in range(ti)]
                claims += [(u, s[4]) if s[4] is not NONE else None]
                cts = []
                for cl in claims:
                    if cl is None:
                        cts.append(NONE)
                        continue
                    origins = sorted((p for p in self.arcs
                                      if len(paths[p]) > i and paths[p][i] == cl),
                                     key=self.arc_key)
                    o = origins[0]                       # exists, else the scan is not a record
                    cts.append(tuple(paths[o][:i]))
                Lo.append((s[0], s[1], s[2], s[3], s[4], s[5], tuple(cts)))
            out.append(tuple(Lo))
        return tuple(out)


def random_branch(rnd, n, h, t, q=3, p=None, mut=frozenset()):
    """A random G0 (mostly along a random order) and Vh, kb taken from the
    scan of a random assignment satisfying G0, so that Vh is reachable."""
    order = list(range(n))
    rnd.shuffle(order)
    p = p if p is not None else rnd.choice([0.4, 0.6, 0.8])
    arcs = set()
    for a in range(n):
        for b in range(a + 1, n):
            if rnd.random() < p:
                arcs.add((order[a], order[b]))
    arcs = sorted(arcs)
    B0 = Branch(n, arcs, h, t, (), {}, q)
    for _ in range(200):
        key = [rnd.randrange(q) * n + v for v in range(n)]
        if all(key[x] < key[y] for x, y in arcs):
            break
    else:
        return None
    # level sets of this assignment's scan
    Vi = set(range(n))
    Gi = set(arcs)
    for i in range(h):
        own = {}
        C = set()
        sel = set()
        lst, thr = {}, {}
        for u in sorted(Vi, key=lambda x: -key[x]):
            T = {v for (x, v) in Gi if x == u}
            new = T - C
            if len(new) > t[i]:
                sel.add(u)
                for v in new:
                    own[v] = u
                C |= new
            else:
                lst[u] = new
                skip = T & C
                if skip:
                    thr[u] = min({own[v] for v in skip}, key=lambda x: key[x])
        G2 = set()
        for (u, v) in Gi:
            if u in sel:
                if own[v] != u:
                    G2.add((u, own[v]))
            elif v not in lst[u]:
                if own[v] != thr[u]:
                    G2.add((thr[u], own[v]))
        Vi, Gi = sel, G2
    kb = {v: key[v] for v in Vi}
    return Branch(n, arcs, h, t, Vi, kb, q, mut)
