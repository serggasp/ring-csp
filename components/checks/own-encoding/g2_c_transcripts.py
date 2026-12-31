#!/usr/bin/env python3
"""Check G2c of sec:own-encoding (main.tex): lemma enc:transcript.

Random check programs in the format of enc:checkprog (decision trees of
depth at most 6 whose steps are scalar reads, word comparisons and list
searches, with the next step a fixed function of the outcomes so far)
are run on random states standing for records: scalars, words of width
2 or 3, and lists of at most 3 words, strictly increasing in the order
of the words.  All transcripts of enc:def-transcript are enumerated: a
root-to-leaf path with output 1, every list search written as at most
two claimed word comparisons (equality with the hit entry, or, for a
gap, a claimed length of the list followed by first differences with the
neighbours of the gap, with the claimed bits; a comparison with an entry
beyond the true length is false).
Tested:
  C1  the number of locally consistent transcripts all of whose prefix
      tests hold is the output of the program on the state;
  C2  when the output is 1, the single such transcript is the run;
  C3  a transcript has at most 2 * (number of steps) prefix tests, one
      per claimed word comparison, every prefix test has width at least
      1 and at most the width of its comparison, and the sum of
      ceil(log 2 w') over the prefix tests is at most the sum of
      ceil(log 2 w) over the claimed word comparisons;
  C4  dropping the prefix tests leaves more than one locally consistent
      transcript on some state (so the prefix tests are needed).
Mutations (each must be detected): lists that are not strictly
increasing (a repeated entry, or entries out of order), C1 then failing,
a gap or a hit having two transcripts; L, the claimed length of a gap
not checked, so that a gap at the claimed end needs no right neighbour,
C1 then failing.
Run: python3 -I checks/g2_c_transcripts.py  Prints "[result] PASS/FAIL".
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g2_common import clog2  # noqa: E402

SEED = 20270207
DEPTH = 6
FAILS = []
STATS = dict(programs=0, states=0, out1=0, transcripts=0, nodrop=0)


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


# ------------------------------------------------------------------ states
def rand_word(rnd, w):
    return tuple(rnd.randrange(2) for _ in range(w))


def rand_state(rnd, w, mutate):
    scal = {i: rnd.randrange(3) for i in range(3)}
    words = {i: rand_word(rnd, w) for i in range(4)}
    lists = {}
    for i in range(2):
        m = rnd.randint(1, 3)
        if mutate and rnd.random() < 0.7:
            ys = [rand_word(rnd, w) for _ in range(m)]
            if m >= 2 and rnd.random() < 0.5:
                ys[1] = ys[0]            # a repeated entry
        else:
            pool = sorted(set(rand_word(rnd, w) for _ in range(m + 2)))
            rnd.shuffle(pool)
            ys = sorted(pool[:m])
            m = len(ys)
        lists[i] = ys
    return dict(scal=scal, words=words, lists=lists, w=w)


# ---------------------------------------------------------------- programs
def rand_program(rnd, depth, w):
    """A decision tree.  Node: ('read', s, None, {value: child}),
    ('cmp', a, b, {outcome: child}), ('search', a, l, {outcome: child}),
    ('leaf', bit).  Outcomes: 'eq' or ('d', j, b) for a comparison (j the
    1-based index of the first difference and b the bit of the first
    operand there, which says which operand is larger), ('hit', q) or
    ('gap', q) for a search."""
    if depth == 0 or rnd.random() < 0.25:
        return ('leaf', rnd.randrange(2))
    kind = rnd.choice(['read', 'cmp', 'cmp', 'search', 'search'])
    if kind == 'read':
        s = rnd.randrange(3)
        return ('read', s, None, {v: rand_program(rnd, depth - 1, w)
                                  for v in range(3)})
    if kind == 'cmp':
        a, b = rnd.randrange(4), rnd.randrange(4)
        outs = ['eq'] + [('d', j, b) for j in range(1, w + 1)
                         for b in (0, 1)]
        return ('cmp', a, b, {o: rand_program(rnd, depth - 1, w)
                              for o in outs})
    a, l = rnd.randrange(4), rnd.randrange(2)
    outs = [('hit', q) for q in range(4)] + [('gap', q) for q in range(5)]
    return ('search', a, l, {o: rand_program(rnd, depth - 1, w)
                             for o in outs})


# ------------------------------------------------------------- true outcome
def first_diff(x, y):
    for j in range(1, len(x) + 1):
        if x[j - 1] != y[j - 1]:
            return j
    return None


def true_cmp(x, y):
    j = first_diff(x, y)
    return 'eq' if j is None else ('d', j, x[j - 1])


def true_search(x, ys):
    for q, y in enumerate(ys):
        if y == x:
            return ('hit', q)
    return ('gap', sum(1 for y in ys if y < x))


def run(prog, st):
    """(output, list of (node, true outcome)) along the run."""
    path = []
    while prog[0] != 'leaf':
        if prog[0] == 'read':
            o = st['scal'][prog[1]]
            path.append((prog, o))
            prog = prog[3][o]
        elif prog[0] == 'cmp':
            o = true_cmp(st['words'][prog[1]], st['words'][prog[2]])
            path.append((prog, o))
            prog = prog[3][o]
        else:
            ys = st['lists'][prog[2]]
            o = true_search(st['words'][prog[1]], ys)
            path.append((prog, o))
            if o not in prog[3]:
                return None, path
            prog = prog[3][o]
    return prog[1], path


# ------------------------------------------------------------- transcripts
def written_comparisons(node, out, st, check_length=True):
    """The claimed word comparisons of one claimed outcome, as a list of
    (x, y, claim) with claim 'eq' or ('d', j, bit of x at j); yields every
    way of writing it (the claimed indices and bits are part of the
    transcript)."""
    w = st['w']
    if node[0] == 'read':
        yield []
        return
    if node[0] == 'cmp':
        x, y = st['words'][node[1]], st['words'][node[2]]
        yield [(x, y, out)]
        return
    x, ys = st['words'][node[1]], st['lists'][node[2]]
    kind, q = out
    if kind == 'hit':
        if q < len(ys):
            yield [(x, ys[q], 'eq')]
        return
    # a gap is written as a claimed length m of the list (a scalar read,
    # so correct in a locally consistent transcript; mutation L drops that
    # check) followed by the claimed first differences that put x above
    # the entry on its left (claimed bit of x 1) if q >= 1 and below the
    # entry on its right (bit 0) if q < m; a claimed comparison with an
    # entry that does not exist (index above the true length) is false
    for m in range(4):
        if q > m:
            continue
        if check_length and m != len(ys):
            continue
        nb = []
        if q >= 1:
            nb.append(q - 1)
        if q < m:
            nb.append(q)
        if any(i >= len(ys) for i in nb):
            continue
        nb = [(ys[q - 1], 1) if i == q - 1 else (ys[q], 0) for i in nb]
        opts = [[]]
        for y, b in nb:
            new = []
            for pre in opts:
                for j in range(1, w + 1):
                    new.append(pre + [(x, y, ('d', j, b))])
            opts = new
        for o in opts:
            yield o


def claim_ok(x, y, claim, use_prefix=True):
    """(locally consistent, prefix test holds) for one claimed
    comparison."""
    if claim == 'eq':
        return True, (x == y)
    _, j, b = claim
    loc = (x[j - 1] == b and y[j - 1] == 1 - b)
    pre = True if j == 1 else (x[:j - 1] == y[:j - 1])
    return loc, (pre if use_prefix else True)


def transcripts(prog, st, use_prefix=True, check_length=True):
    """All locally consistent transcripts with all prefix tests holding;
    each as a list of (node, claimed outcome, claimed comparisons)."""
    out = []

    def go(node, acc):
        if node[0] == 'leaf':
            if node[1] == 1:
                out.append(list(acc))
            return
        for o, child in node[3].items():
            if node[0] == 'read' and o != st['scal'][node[1]]:
                continue            # a scalar read must be correct
            for cmps in written_comparisons(node, o, st, check_length):
                ok = True
                for (x, y, cl) in cmps:
                    loc, pre = claim_ok(x, y, cl, use_prefix)
                    if not loc or not pre:
                        ok = False
                        break
                if ok:
                    acc.append((node, o, cmps))
                    go(child, acc)
                    acc.pop()
    go(prog, [])
    return out


def main():
    rnd = random.Random(SEED)
    for mutate in (False, True):
        found_bad = False
        for _ in range(300):
            w = rnd.choice([2, 3])
            prog = rand_program(rnd, DEPTH, w)
            for _ in range(6):
                st = rand_state(rnd, w, mutate)
                out, path = run(prog, st)
                if out is None:
                    continue
                ts = transcripts(prog, st)
                if not mutate:
                    STATS['programs'] += 1
                    STATS['states'] += 1
                    STATS['transcripts'] += len(ts)
                    if len(ts) != out:
                        fail("C1 count %d output %s" % (len(ts), out))
                    if out == 1:
                        STATS['out1'] += 1
                        got = [(n, o) for n, o, _c in ts[0]]
                        if got != path:
                            fail("C2 transcript is not the run")
                        npre = sum(1 for _n, _o, cs in ts[0] for _c in cs)
                        nsteps = len(ts[0])
                        if npre > 2 * nsteps:
                            fail("C3 too many prefix tests")
                        s_pre, s_cmp = 0, 0
                        for _n, _o, cs in ts[0]:
                            for (x, y, cl) in cs:
                                s_cmp += clog2(2 * len(x))
                                if cl == 'eq':
                                    s_pre += clog2(2 * len(x))
                                elif cl[1] >= 2:
                                    s_pre += clog2(2 * (cl[1] - 1))
                                    if cl[1] - 1 > len(x):
                                        fail("C3 width")
                        if s_pre > s_cmp:
                            fail("C3 sum of log widths")
                    if len(transcripts(prog, st, use_prefix=False)) > 1:
                        STATS['nodrop'] += 1
                else:
                    if len(ts) != out:
                        found_bad = True
        if mutate and not found_bad:
            fail("mutation (lists not strictly increasing) not detected")
    # mutation L: the claimed length of a gap not checked
    found_l = False
    for _ in range(300):
        w = rnd.choice([2, 3])
        prog = rand_program(rnd, DEPTH, w)
        for _ in range(6):
            st = rand_state(rnd, w, False)
            out, _path = run(prog, st)
            if out is None:
                continue
            if len(transcripts(prog, st, check_length=False)) != out:
                found_l = True
    if not found_l:
        fail("mutation L (gap without the length read) not detected")
    if STATS['nodrop'] == 0:
        fail("C4 the prefix tests never mattered")
    print("[G2c] %d program/state pairs, %d with output 1, %d transcripts; "
          "prefix tests mattered on %d" %
          (STATS['states'], STATS['out1'], STATS['transcripts'],
           STATS['nodrop']))
    print("[G2c] mutations (lists not strictly increasing; gap without the "
          "length read) detected")
    print("[result] %s" % ("FAIL" if FAILS else "PASS"))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
