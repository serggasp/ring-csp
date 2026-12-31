#!/usr/bin/env python3
"""Check G1c of sec:own-encoding (main.tex): lemma enc:checkprog (check programs).

On the instances of check G1b (all order records passing (D1)-(D7), false
ones included, every choice of origins), the program P_p of the proof of
enc:checkprog is run as a sequence of scalar reads, word comparisons and
list searches on binary words (colours written in the width w_i of
enc:def-scan; here col_i = task index, as in G1b).  Every operand is read
through an accessor that records its home; verified for every record and
every position p = (u0, v0):
  - the output equals the error bit z_p of enc:def-error (g1_common.zbit);
  - every home of a step at level j is tl_j(u0) or hd_j(v0), computed
    independently by enc:def-paths (nulls persistent);
  - at most c0 (h + 1) steps, c0 = 10; operand widths at most w_{i+1} at
    level i < h and D at level h;
  - the outcome bits, sum of ceil(log2(#outcomes)), are counted and reported.
Mutation (must be detected): step (7) omitted (the program moves on even
when the threshold equals the owner); its output then differs from z_p.
Run: python3 -I checks/g1_c_checkprog.py   Prints "[result] PASS"/"FAIL".
"""
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g1_common import random_branch, NONE  # noqa: E402

SEED = 20261229
C0 = 10
DKEY = 6          # width of the keys at level h in these checks


def width(B, i):
    Delta = max(1, max(sum(1 for a in B.arcs if a[0] == v) for v in range(B.n)),
                max(sum(1 for a in B.arcs if a[1] == v) for v in range(B.n)))
    return math.ceil(32 * 4 ** i * math.log2(2 * Delta + 1)) + 1


def word(x, w):
    return [(x >> (w - 1 - k)) & 1 for k in range(w)]


def compare(a, b):
    assert len(a) == len(b)
    for k in range(len(a)):
        if a[k] != b[k]:
            return (k, 'first' if a[k] > b[k] else 'second')
    return 'equal'


def search(x, lst):
    for k, y in enumerate(lst):
        c = compare(x, y)
        if c == 'equal':
            return ('hit', k)
        if c[1] == 'second':
            return ('gap', k)
    return ('gap', len(lst))


def paths(B, r, u0, v0):
    """tl_j(u0), hd_j(v0) for j <= h by enc:def-paths (None = null)."""
    tl, hd = [u0], [v0]
    for j in range(B.h):
        Vj = B.V(r, j)
        t, x = tl[-1], hd[-1]
        if t is None or t not in Vj:
            tl.append(None)
        else:
            tl.append(t if r[j][t][0] == 1 else r[j][t][3])
        if x is None or x not in Vj:
            hd.append(None)
        else:
            hd.append(r[j][x][1])
    return tl, hd


class Run:
    def __init__(self, B, r, p, mutate=False):
        self.B, self.r, self.p, self.mutate = B, r, p, mutate
        self.homes = []          # (level, task)
        self.steps = 0
        self.bits = 0
        self.maxw = {}

    def slot(self, i, home, k):
        self.homes.append((i, home))
        return self.r[i][home][k]

    def read(self, i, home, k, f):
        self.steps += 1
        self.bits += 1
        return f(self.slot(i, home, k))

    def cmp(self, i, a, b, w):
        self.steps += 1
        self.maxw[i] = max(self.maxw.get(i, 0), w)
        self.bits += math.ceil(math.log2(2 * w + 1))
        return compare(word(a, w), word(b, w))

    def run(self):
        B, r = self.B, self.r
        u0, v0 = self.p
        u, v = u0, v0
        for i in range(B.h):
            w = width(B, i)
            s = self.read(i, u, 0, lambda x: x)                        # (1)
            e = self.read(i, v, 1, lambda x: int(x is not NONE))       # (2)
            q_own = None
            if e:                                                      # (3)
                q_own = self.cmp(i, self.slot(i, v, 1), u, w)
                self.homes.append((i, u))
            hit = None
            if s == 0:                                                 # (4)
                lst = self.slot(i, u, 2)
                self.homes.append((i, v))
                self.steps += 1
                self.maxw[i] = max(self.maxw.get(i, 0), w)
                self.bits += math.ceil(math.log2(2 * B.t[i] + 2))
                hit = search(word(v, w), [word(x, w) for x in lst])
            ep = None
            q_wit = None
            q_thr = None
            if s == 0:
                ep = self.read(i, u, 3, lambda x: int(x is not NONE))  # (5)
                if ep:                                                 # (6)
                    q_wit = self.cmp(i, self.slot(i, u, 4), v, w)
                    self.homes.append((i, v))
                if hit[0] == 'gap' and ep and e and not self.mutate:   # (7)
                    q_thr = self.cmp(i, self.slot(i, u, 3), self.slot(i, v, 1), w)
            # (8) claims equal to (u, v)
            bad3 = False
            pw = lambda a: a[0] * (1 << width(B, i)) + a[1]
            claims = []
            if q_own == 'equal':
                c = self.slot(i, v, 6)[0]
                claims.append(c[0] if c else (u, v))
            if hit is not None and hit[0] == 'hit':
                c = self.slot(i, u, 6)[1 + hit[1]]
                claims.append(c[0] if c else (u, v))
            if q_wit == 'equal':
                c = self.slot(i, u, 6)[B.t[i] + 1]
                claims.append(c[0] if c else (u, v))
            for o in claims:
                self.homes.append((i, u))      # the constant operand pi_i(p)
                res = self.cmp(i, pw(o), pw(self.p), 2 * w)
                if res != 'equal' and res[1] == 'first':
                    bad3 = True
            if s == 1 and not e:
                return 1
            if s == 0 and hit[0] == 'gap':
                if not ep or not e:
                    return 1
                if q_thr == 'equal' and q_wit != 'equal' and q_wit[1] == 'first':
                    return 1
            if bad3:
                return 1
            if s == 1:
                if q_own == 'equal':
                    return 0
                v = self.slot(i, v, 1)
            else:
                if hit[0] == 'hit' or q_thr == 'equal':
                    return 0
                u, v = self.slot(i, u, 3), self.slot(i, v, 1)
        # level h
        self.homes.append((B.h, u))
        self.homes.append((B.h, v))
        res = self.cmp(B.h, B.kb[u], B.kb[v], DKEY)
        return 0 if res != 'equal' and res[1] == 'second' else 1


def main():
    rnd = random.Random(SEED)
    n_inst = n_rec = n_runs = fails = 0
    maxsteps = maxbits = 0
    det = False
    while n_inst < 60:
        n = rnd.randint(3, 6)
        h = rnd.choice([1, 2])
        t = [rnd.choice([1, 2]) for _ in range(h)]
        B = random_branch(rnd, n, h, t, q=3, p=rnd.choice([0.4, 0.6, 0.8, 0.9]))
        if B is None:
            continue
        n_inst += 1
        R = B.records()
        n_rec += len(R)
        for r in R:
            for p in B.arcs:
                n_runs += 1
                R1 = Run(B, r, p)
                out = R1.run()
                if out != B.zbit(r, p):
                    fails += 1
                tl, hd = paths(B, r, *p)
                for (j, x) in R1.homes:
                    if x is None or x not in (tl[j], hd[j]):
                        fails += 1
                if R1.steps > C0 * (B.h + 1):
                    fails += 1
                for i, w in R1.maxw.items():
                    if i < B.h and w > width(B, i + 1):
                        fails += 1
                    if i == B.h and w > DKEY:
                        fails += 1
                maxsteps = max(maxsteps, R1.steps)
                maxbits = max(maxbits, R1.bits)
                if not det and Run(B, r, p, mutate=True).run() != B.zbit(r, p):
                    det = True
    print("instances %d, records %d, program runs %d, failures %d; most steps %d, "
          "most outcome bits %d" % (n_inst, n_rec, n_runs, fails, maxsteps, maxbits))
    print("mutation 'step (7) omitted' detected:", det)
    ok = fails == 0 and det and n_runs > 10000
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
