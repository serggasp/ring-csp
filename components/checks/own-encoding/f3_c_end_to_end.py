"""Check F3c: Part F end to end on a tiny normal form (enc:reduction-fixed).

Instance I_1 (a normal form, built directly): tasks bot (domain {0}),
u, x (domain {0,1}); U = {u}; a constraint c on {u,x} with random 0/1 values
on the three order types; optionally the weak comparison u <= x (an arc).
Tie ranks iota(bot,u,x) = (0,1,2), D_iota = 2, one value digit, D = 3.
Items: the test pairs (bot,u) and (u,x) and the arc. Copy graph Gamma as in
enc:def-copy-fixed (9 vertices with the arc, 7 without), B_e = 2 or 3, so
that there are several pieces and exterior data.

For every field f (all digits, bits and allowed bound records) and every
spanning tree T of Gamma containing the copy edges (false trees included),
and for every non-tree edge, the full family of codes of enc:def-codes
(all grades, both branches, over the fields F_rho' given by the first
irreducible polynomial of degree rho'+ceil(log2(2w)), w = w_nu):

  direct side:  F(f,T), pin-consistency and the names nu_{T,e} from the
                global components of T (definitions in enc:def-kruskal,
                enc:def-exposure);
  local side:   the assembly data found by exhaustive search (as in F3b),
                the pieces out_h of the hosts, and the checks (C7): names by
                enc:exposure (v) from the piece and the exterior graph of the
                candidate, local conflicts, statuses, F_h = F_loc, and
                (E3), F_ext on the candidate alone; the kept condition
                sum phi + F_ext = F; (C3), (C4) from outcomes.

It verifies, for random A: (1) the per-(f,T) data agree; (2) the record
identity Z_A(I_1) = sum over (f, T = T*, pin-consistent) of
2^F varpi(f) A(a_U(f)); (3) the end-to-end identity (enc:eq-fixed)
Z_A(I_1) = sum_F 2^F round(sum_{(sigma,e)} sigma 2^{-e} N_{sigma,e}(A)),
where N_{sigma,e}(A) is the sum of A(y) over the locally valid terms of
L_{F,X} with kept outer data (by enc:counting this is sum_o Z(Q_o^A); the
contraction of Q_o itself is checked generically by F2a and is not
repeated here, as its message variables are too many for brute force).
With all grades kept the expansion is exact, so (3) holds without error.

Inactive vertices carry full local values as in F3b: S_v ranges over all
connected sets of at most B_e vertices containing v, and (A2) forces
S_v = {v} when a_v = 0. The local side weights every (f, T) by the number
n(x) of assembly data found, so an overcount would show in (3). The runs
use ell_0 = 1 (B_e = 2, 3) and ell_0 = 2 (B_e = 4, where pieces of 4
vertices have internal nodes at the skipped depth 1).

Mutations: (M1) F_h counts components with terminals too; (M2) the top
names a component with a terminal by its least vertex; (I) S_v is free when
a_v = 0 (an error found in review). Each must break (3).
Run: python3 -I f3_c_end_to_end.py
"""
import itertools
import math
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f3_common as C  # noqa: E402
from f3_b_assembly import count_assembly  # noqa: E402

D, DI = 3, 2
IOTA = {"bot": 0, "u": 1, "x": 2}
DOM = {"bot": (0, 0), "u": (0, 1), "x": (0, 1)}


def bits_of(k):
    return [(k >> (D - i)) & 1 for i in range(1, D + 1)]  # digit 1 = MSB


def key(v, a):
    return a * (1 << DI) + IOTA[v]


def first_diff(k1, k2):
    b1, b2 = bits_of(k1), bits_of(k2)
    for i in range(D):
        if b1[i] != b2[i]:
            return i + 1, b1[i]
    return None


# --------------------------------------------------------------- GF(2^m)

def irreducible(m):
    for p in range(1 << m, 1 << (m + 1)):
        if all(polymod(p, q) != 0 for q in range(2, 1 << (m // 2 + 1)) if q.bit_length() - 1 >= 1):
            return p
    raise ValueError


def polymod(a, b):
    db = b.bit_length() - 1
    while a and a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def gfmul(a, b, p, m):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> m:
            a ^= p
    return r


FIELD = {}


def field(m):
    if m not in FIELD:
        FIELD[m] = irreducible(m)
    return FIELD[m]


def feval(word, w, xi, p, m):
    # f_x(xi) = sum_{j=1}^w x_j xi^{j-1}, x_j the j-th bit (LSB first)
    r, pw = 0, 1
    for j in range(w):
        if (word >> j) & 1:
            r ^= pw
        pw = gfmul(pw, xi, p, m)
    return r


ETA_CACHE = {}


def eta_count(x, y, rho, w):
    """number of xi in F_rho with f_x(xi) = f_y(xi), for 0 < rho < w."""
    k = (x, y, rho, w)
    if k not in ETA_CACHE:
        m = rho + math.ceil(math.log2(2 * w))
        p = field(m)
        ETA_CACHE[k] = sum(1 for xi in range(1 << m) if feval(x, w, xi, p, m) == feval(y, w, xi, p, m))
    return ETA_CACHE[k]


def code_distribution(x, y, w):
    """dict (grade, exponent, sign) -> number of valid codes (both checks)."""
    L = math.ceil(math.log2(2 * w))
    dist = {}
    for rho in range(1, w + 1):
        # branch + eta_rho
        if rho < w:
            c = eta_count(x, y, rho, w)
            if c:
                dist[(rho, rho + L, 1)] = dist.get((rho, rho + L, 1), 0) + c
        elif x == y:
            dist[(rho, 0, 1)] = dist.get((rho, 0, 1), 0) + 1
        # branch - eta_{rho-1}
        r1 = rho - 1
        if 0 < r1 < w:
            c = eta_count(x, y, r1, w)
            if c:
                dist[(rho, r1 + L, -1)] = dist.get((rho, r1 + L, -1), 0) + c
    return dist


def convolve(d1, d2):
    out = {}
    for (g1, e1, s1), c1 in d1.items():
        for (g2, e2, s2), c2 in d2.items():
            k = (g1 + g2, e1 + e2, s1 * s2)
            out[k] = out.get(k, 0) + c1 * c2
    return out


# ------------------------------------------------------------- instance

def build(with_arc, rng):
    items = [("bot", "u", "test"), ("u", "x", "test")]
    if with_arc:
        items.append(("u", "x", "arc"))
    tasks = ["bot", "u", "x"]
    labels = [("anchor", v) for v in tasks]
    portof = {}
    for i, (a, b, _) in enumerate(items):
        for z in (a, b):
            portof[(i, z)] = len(labels)
            labels.append(("port", i, z))
    n = len(labels)
    perm = list(range(n))
    rng.shuffle(perm)
    vid = {lab: perm[i] for i, lab in enumerate(labels)}
    edges, copy, item_edge, dummy = [], set(), {}, []
    eid = 0
    for v in tasks:
        path = [vid[("anchor", v)]] + [vid[("port", i, v)] for i in range(len(items)) if v in items[i][:2]]
        for a, b in zip(path, path[1:]):
            edges.append([eid, a, b, D + 1])
            copy.add(eid)
            eid += 1
    for i, (a, b, _) in enumerate(items):
        edges.append([eid, vid[("port", i, a)], vid[("port", i, b)], None])
        item_edge[i] = eid
        eid += 1
    for a, b in zip(tasks, tasks[1:]):
        edges.append([eid, vid[("anchor", a)], vid[("anchor", b)], 0])
        dummy.append(eid)
        eid += 1
    fc = {t: rng.randint(0, 1) for t in "<=>"}
    return dict(items=items, tasks=tasks, vid=vid, n=n, edges=edges, copy=copy,
                item_edge=item_edge, dummy=dummy, fc=fc, with_arc=with_arc)


def allowed_bounds(v):
    lo, hi = DOM[v]
    al, om = key(v, lo), key(v, hi)
    bm = ["eq"] + [j for j in range(1, D + 1) if bits_of(al)[j - 1] == 0]
    bp = ["eq"] + [j for j in range(1, D + 1) if bits_of(om)[j - 1] == 1]
    return [(a, b) for a in bm for b in bp]


def fields(inst):
    per_item = []
    for (a, b, kind) in inst["items"]:
        per_item.append([(j, bb) for j in range(1, D + 1) for bb in ((0,) if kind == "arc" else (0, 1))])
    per_task = [allowed_bounds(v) for v in inst["tasks"]]
    for it in itertools.product(*per_item):
        for bd in itertools.product(*per_task):
            yield it, bd


def outcome(j, b):
    if j > D - DI:
        return "="
    return "<" if b == 0 else ">"


def pins_of(inst, f):
    it, bd = f
    pins = {}
    for i, (a, b, _) in enumerate(inst["items"]):
        j, bb = it[i]
        pins.setdefault(inst["vid"][("port", i, a)], set()).add((j, bb))
        pins.setdefault(inst["vid"][("port", i, b)], set()).add((j, 1 - bb))
    for t, v in enumerate(inst["tasks"]):
        lo, hi = DOM[v]
        al, om = bits_of(key(v, lo)), bits_of(key(v, hi))
        bm, bp = bd[t]
        P = pins.setdefault(inst["vid"][("anchor", v)], set())
        upto = D if bm == "eq" else bm - 1
        for d in range(1, upto + 1):
            P.add((d, al[d - 1]))
        if bm != "eq":
            P.add((bm, 1))
        upto = D if bp == "eq" else bp - 1
        for d in range(1, upto + 1):
            P.add((d, om[d - 1]))
        if bp != "eq":
            P.add((bp, 0))
        io = bits_of(IOTA[v])
        for d in range(D - DI + 1, D + 1):
            P.add((d, io[d - 1]))
    return pins


def varpi_aU(inst, f):
    it, _ = f
    o_bu = outcome(*it[0])
    o_ux = outcome(*it[1])
    return inst["fc"][o_ux], (1 if o_bu == "<" else 0)


def edges_with_weights(inst, f):
    it, _ = f
    E = []
    for e in inst["edges"]:
        w = e[3]
        if w is None:
            i = [k for k, v in inst["item_edge"].items() if v == e[0]][0]
            w = it[i][0]
        E.append((e[0], e[1], e[2], w))
    return E


def kruskal_max(n, E, copy):
    order = sorted(E, key=lambda e: C.prio(e), reverse=True)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    T = set()
    for e in order:
        a, b = find(e[1]), find(e[2])
        if a != b:
            parent[a] = b
            T.add(e[0])
    return frozenset(T)


def direct_Z(inst, A):
    tot = 0
    for au in (0, 1):
        for ax in (0, 1):
            if inst["with_arc"] and not key("u", au) < key("x", ax):
                continue
            o = "<" if au < ax else ("=" if au == ax else ">")
            tot += A[au] * inst["fc"][o]
    return tot


def run(with_arc, Be, seed, mut=None, nA=3, ell0=1):
    rng = random.Random(seed)
    inst = build(with_arc, rng)
    n, copy = inst["n"], inst["copy"]
    w = math.ceil(math.log2(n + 1))
    unit = {x: 1 for x in range(n)}
    E0 = [tuple(e[:3]) + (1,) for e in inst["edges"]]
    sts = C.spanning_trees(n, E0, copy)
    dist = C.dist_matrix(n, E0)
    As = [{0: rng.randint(0, 7), 1: rng.randint(0, 7)} for _ in range(nA)]
    S_direct = [dict() for _ in As]      # F -> S_F(A) via T = T*
    R_local = [dict() for _ in As]       # F -> sum sigma 2^-e N_{sigma,e}
    mism = 0
    # assembly per T is independent of f except priorities of cut edges:
    # we search it per (T, weights).
    asm_cache = {}
    skipped = [0]
    for f in fields(inst):
        E = edges_with_weights(inst, f)
        pins = pins_of(inst, f)
        vp, aU = varpi_aU(inst, f)
        Tstar = kruskal_max(n, E, copy)
        wkey = tuple(e[3] for e in E)
        for T in sts:
            adj = C.adj_of(n, E, T)
            # ---- direct
            Fd, okd = 0, True
            for j in range(1, D + 1):
                for K in C.components(range(n), adj, keep=lambda e, j=j: e[3] > j):
                    s = C.status(K, pins, j)
                    okd &= s != "conflict"
                    Fd += s == "none"
            pieces = C.exposure(n, adj, unit, Be)
            core = C.core_of(pieces, adj, unit)
            for h, P, fl in pieces:
                if len(P) >= 2 and any(len(Y) >= 2 for Y in C.split(P, adj)[1][1:]):
                    skipped[0] += 1   # internal node at depth 1, skipped if ell_0 >= 2
                    break
            V, XE, term, comp = C.exterior_graph(pieces, adj, core[1])
            terminals = set().union(*term.values())
            if okd and vp == 1 and T == Tstar:
                for k, A in enumerate(As):
                    S_direct[k][Fd] = S_direct[k].get(Fd, 0) + A[aU]
            nontree = [e for e in E if e[0] not in T]
            names_d = {}
            for e in nontree:
                th = C.prio(e)
                names_d[e[0]] = (C.name_direct(n, adj, th, e[1], terminals),
                                 C.name_direct(n, adj, th, e[2], terminals))
            # ---- local: assembly data (exhaustive search, as F3b)
            ak = (T, wkey)
            if ak not in asm_cache:
                asm_cache[ak] = count_assembly(n, E, T, core, Be, ell0, dist,
                                               inactive_free=(mut == "I"))
            nx = asm_cache[ak]   # n(x): completions of the assembly fields
            if nx != 1 and mut is None:
                mism += 1
            if nx == 0:
                continue
            # (C7) at the hosts, from the pieces and the candidate
            Fl, okl, tstat = 0, True, {}
            for h, P, fl in pieces:
                for j in range(1, D + 1):
                    for K in C.components(P, adj, keep=lambda e, j=j: e[3] > j):
                        s = C.status(K, pins, j)
                        if not (K & term[h]) or mut == "M1":
                            okl &= s != "conflict"
                            Fl += s == "none"
                        for t in K & term[h]:
                            tstat[(t, j)] = s
            for j in range(1, D + 1):
                for K in C.comps_labelled(V, XE, (j, C.INF)):
                    ts = [t for t in K if t in terminals]
                    if ts:
                        s = C.combine(tstat[(t, j)] for t in ts)
                        okl &= s != "conflict"
                        Fl += s == "none"
            host_of = {x: h for h, P, fl in pieces for x in P}
            Pof = {h: P for h, P, fl in pieces}
            names_l = {}
            for e in nontree:
                th = C.prio(e)
                pair = []
                for z in (e[1], e[2]):
                    h = host_of[z]
                    if mut == "M2":
                        Cz = [K for K in C.components(Pof[h], adj, keep=lambda ee: C.above(ee, th)) if z in K][0]
                        pair.append(min(Cz))
                    else:
                        pair.append(C.name_local(adj, th, z, Pof[h], term[h], V, XE, terminals))
                names_l[e[0]] = tuple(pair)
            if mut is None and (okl != okd or (okd and Fl != Fd) or names_l != names_d):
                mism += 1
            if not okl or vp != 1:
                continue
            dist_codes = {(0, 0, 1): 1}
            for e in nontree:
                dist_codes = convolve(dist_codes, code_distribution(*names_l[e[0]], w))
            val = sum(Fraction(s * c, 2 ** ex) for (g, ex, s), c in dist_codes.items())
            for k, A in enumerate(As):
                R_local[k][Fl] = R_local[k].get(Fl, 0) + val * A[aU] * nx
    res = []
    for k, A in enumerate(As):
        Z = direct_Z(inst, A)
        rec = sum(2 ** F * S for F, S in S_direct[k].items())
        e2e = sum(2 ** F * math.floor(v + Fraction(1, 2)) for F, v in R_local[k].items())
        res.append((Z, rec, e2e))
    run.skipped = skipped[0]
    return mism, res


if __name__ == "__main__":
    allok = True
    for with_arc, Be, seed, ell0 in ((False, 2, 1, 1), (False, 3, 2, 1), (True, 3, 3, 1),
                                     (True, 4, 6, 2), (False, 4, 9, 2)):
        mism, res = run(with_arc, Be, seed, ell0=ell0)
        ok = mism == 0 and all(Z == r == e for Z, r, e in res) and any(Z for Z, _, _ in res)
        if ell0 == 2:
            print(f"  (f, T) pairs with an internal node at the skipped depth 1: {run.skipped}")
            if with_arc:   # 9 vertices: pieces of 4 vertices with a skipped internal node
                ok &= run.skipped > 0
        allok &= ok
        print(f"F3c arc={with_arc} B_e={Be} ell_0={ell0}: per-(f,T) mismatches {mism}; "
              f"(Z_A, record identity, end to end) = {res}")
    assert allok, "F3c FAILED"
    for m in ("M1", "M2", "I"):
        mism, res = run(False, 2, 1, mut=m)
        det = any(Z != e for Z, r, e in res)
        print(f"  mutation {m}: {res} -> detected {det}")
        assert det, f"mutation {m} not detected"
    print("F3c: all checks passed; all mutations detected")
