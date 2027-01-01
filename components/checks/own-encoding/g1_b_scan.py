#!/usr/bin/env python3
"""Check G1b of sec:own-encoding (main.tex): lemma enc:scan-exact, with origins enumerated.

Random digraphs G0 (the positions of a fixed exterior branch) on n <= 7
tasks, h in {1, 2}, t_i in {1, 2}, a set Vh with fixed keys taken from the
scan of a random assignment, assignments as linear orders of the tasks
(g1_common.Branch.assignments), orders prec_i by task index.  All order records passing (D1)-(D7) are enumerated
by g1_common.Branch.records (every slot over its whole domain, every choice
of origins, i.e. every certificate), their error words computed by
enc:def-error.  Verified, for every instance:
  (a) the scan records sc(a) of the assignments a with keys in I^b that
      satisfy G0 and have V_h = Vh pass (D1)-(D7) and have error word 0,
      and they are exactly the zero-error records whose retained arcs some
      assignment with keys in I^b satisfies (zero-error records whose
      retained arcs no such assignment satisfies can exist; the lemma says
      nothing about them, and they contribute 0 to enc:record-identity);
  (b) for every zero-error record r, the assignments with keys in I^b that
      satisfy the retained arcs of r are exactly those whose scan is r;
  (c) (iii): |V_{i+1}(r)| (t_i + 1) <= |V_i(r)|, at most (2 t_i + 2)|V_i(r)|
      retained arcs of level i, spans of G_i(r) at most 4^i, guards and
      threshold arcs at most 2 * 4^i, for every record; non-null entries of
      levels j <= j' of head paths at distance at most (4^j' - 4^j)/3, of
      tail paths at most 2 (4^j' - 4^j)/3.
Mutations (each must be detected on some instance): (Z3) dropped; guards
dropped from the retained arcs; the witness clause of (Z2) dropped.
Run: python3 -I checks/g1_b_scan.py   Prints "[result] PASS"/"FAIL".
"""
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g1_common import Branch, random_branch, NONE  # noqa: E402

SEED = 20261229


def check_instance(B, verbose=False):
    R = B.records()
    Rset = set(R)
    zero = [r for r in R if not any(B.zword(r))]
    zset = set(zero)
    fails = []
    # (c)
    for r in R:
        for i in range(B.h):
            Vi, Vn = B.V(r, i), B.V(r, i + 1)
            if len(Vn) * (B.t[i] + 1) > len(Vi):
                fails.append('quota')
            for (u, v) in B.G(r, i):
                if not B.inball(v, u, 4 ** i):
                    fails.append('span')
            L = r[i]
            cnt = sum(1 for v in range(B.n) if L[v][1] is not NONE)
            for u in range(B.n):
                for v in L[u][2]:
                    cnt += 1 + (L[v][1] is not NONE)
                    if L[v][1] is not NONE and not B.inball(L[v][1], u, 2 * 4 ** i):
                        fails.append('guard span')
                if L[u][3] is not NONE:
                    cnt += 1
                    if not B.inball(L[u][3], u, 2 * 4 ** i):
                        fails.append('thr span')
            if cnt > (2 * B.t[i] + 2) * len(Vi):
                fails.append('retained count')
        # (c), distances along head and tail paths (enc:def-paths)
        for v in range(B.n):
            hd, tl = [v], [v]
            for j in range(B.h):
                Vj = B.V(r, j)
                x = hd[-1]
                hd.append(r[j][x][1] if x is not NONE and x in Vj else NONE)
                y = tl[-1]
                if y is NONE or y not in Vj:
                    tl.append(NONE)
                else:
                    tl.append(y if r[j][y][0] == 1 else r[j][y][3])
            for path, c, tag in ((hd, 1, 'head'), (tl, 2, 'tail')):
                for j in range(B.h + 1):
                    for jj in range(j, B.h + 1):
                        a, b = path[j], path[jj]
                        if a is not NONE and b is not NONE and \
                                not B.inball(b, a, c * (4 ** jj - 4 ** j) // 3):
                            fails.append(tag + ' path distance')
    # (a), (b)
    scans = {}
    asg = list(B.assignments())
    for key in asg:
        if all(key[x] < key[y] for x, y in B.arcs):
            s = B.scan(key)
            if s is not None:
                scans.setdefault(s, []).append(key)
    for s in scans:
        if s not in Rset:
            fails.append('scan record fails a direct check')
    for s in scans:
        if s not in zset:
            fails.append('scan record with an error')
    unreal = 0
    for r in zero:
        ret = B.retained(r)
        sat = [key for key in asg if all(key[x] < key[y] for x, y in ret)]
        if not sat:
            unreal += 1
            continue
        if sorted(sat) != sorted(scans.get(r, [])):
            fails.append('retained arcs of a zero-error record')
    if len(zero) - unreal != len(scans):
        fails.append('realised zero-error records != scan records')
    return fails, len(R), len(zero), unreal


def instances(rnd, count, nmax=7):
    out = []
    while len(out) < count:
        n = rnd.randint(3, nmax)
        h = rnd.choice([1, 2])
        t = [rnd.choice([1, 2]) for _ in range(h)]
        B = random_branch(rnd, n, h, t, q=3, p=rnd.choice([0.4, 0.6, 0.8, 0.9]))
        if B is None:
            continue
        out.append((n, h, t, B))
    return out


def main():
    t0 = time.time()
    rnd = random.Random(SEED)
    tot_R = tot_zero = n_inst = fails = n_h2 = tot_unreal = 0
    multi_origin = 0
    for (n, h, t, B) in instances(rnd, 140):
        if n >= 7 and len(B.arcs) > 9:
            continue
        f, nR, nz, nu = check_instance(B)
        tot_unreal += nu
        n_inst += 1
        n_h2 += h == 2
        tot_R += nR
        tot_zero += nz
        if f:
            fails += 1
            print("  FAIL", n, h, t, B.arcs, sorted(B.Vh), f[:3])
    print("instances %d (h = 2 in %d), records passing (D1)-(D7) %d, zero-error %d "
          "(of which %d with no assignment), failures %d"
          % (n_inst, n_h2, tot_R, tot_zero, tot_unreal, fails))
    # records that differ only in their certificates (choices of origins)
    rnd2 = random.Random(SEED + 7)
    for (n, h, t, B) in instances(rnd2, 40, nmax=6):
        if h == 1:
            continue
        R = B.records()
        sem = {}
        for r in R:
            k = tuple(tuple(s[:6] for s in L) for L in r)
            sem[k] = sem.get(k, 0) + 1
        multi_origin += sum(1 for k in sem if sem[k] > 1)
    print("semantic records with several choices of origins:", multi_origin)
    # mutations
    det = {}
    for m in ('no-Z3', 'no-guards', 'no-wit-clause'):
        rnd3 = random.Random(SEED + 11)
        det[m] = False
        for (n, h, t, B) in instances(rnd3, 300, nmax=6):
            Bm = Branch(B.n, B.arcs, B.h, B.t, B.Vh, B.kb, B.q, mut={m})
            f, _, _, _ = check_instance(Bm)
            if f:
                det[m] = True
                break
        print("mutation %s detected:" % m, det[m])
    print("time %.1fs" % (time.time() - t0))
    ok = fails == 0 and all(det.values()) and tot_zero > 50 and multi_origin > 0 and n_h2 > 20
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
