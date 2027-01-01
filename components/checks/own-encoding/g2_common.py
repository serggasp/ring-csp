"""Shared helpers for the G2 checks of sec:own-encoding (main.tex) (Part G).

Rows, candidates and the potential Phi of enc:def-rows and enc:rows;
check programs, transcripts and prefix tests of enc:checkprog and
enc:def-transcript; the codes of enc:def-codes over small fields.
Everything is brute force and exact (integers and Fraction).
"""
import itertools
from fractions import Fraction


def clog2(n):
    """ceil(log2 n) for n >= 1."""
    return (n - 1).bit_length()


def weight(z):
    return sum(z)


def binom(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for j in range(k):
        r = r * (n - j) // (j + 1)
    return r


# ------------------------------------------------------- rows (enc:def-rows)
def row_of_candidate(cand, M0):
    """The set of positions of odd total coefficient in a list of pairs."""
    tot = [0] * M0
    for p, c in cand:
        tot[p] ^= c
    return frozenset(p for p in range(M0) if tot[p])


def candidate_rows(M0, d):
    """{row: (number of candidates giving it, least candidate)} for all
    (2 M_0)^d candidates, in the fixed order of candidates."""
    out = {}
    pairs = [(p, c) for p in range(M0) for c in (0, 1)]
    for cand in itertools.product(pairs, repeat=d):
        r = row_of_candidate(cand, M0)
        if r in out:
            n, first = out[r]
            out[r] = (n + 1, first)
        else:
            out[r] = (1, cand)
    return out


def passes(z, row):
    return sum(z[p] for p in row) % 2 == 0


def trial_count(words, rows, k_star):
    """C(S) of enc:def-rows by brute force over a multiset of error words."""
    tot = 0
    for z in words:
        if all(passes(z, r) for r in rows):
            tot += binom(weight(z), k_star)
    return tot


def loads(rows, M0):
    ld = [0] * M0
    for r in rows:
        for p in r:
            ld[p] += 1
    return ld


def phi(words, rows, M0, k_star, H_b):
    """The potential of enc:rows, exactly."""
    s = len(rows)
    first = Fraction(4, 3) ** s * Fraction(trial_count(words, rows, k_star),
                                           1 << H_b)
    second = Fraction(sum(1 << x for x in loads(rows, M0)),
                      M0) / (Fraction(k_star + 2, k_star) ** s)
    return first + second


def select_rows(words, M0, k_star, H_b, nu, d):
    """The deterministic procedure of enc:rows.  Returns (rows, trace);
    trace[j] is a dict with the potential before and after step j+1, the
    mean of Phi, of C and of sum 2^ld over the candidates, the values of
    C and of sum 2^ld before the step, and the largest load in a set
    evaluated at that step."""
    cands = candidate_rows(M0, d)
    order = sorted(cands.items(), key=lambda kv: kv[1][1])
    rows = []
    trace = []
    for _ in range(nu):
        before = phi(words, rows, M0, k_star, H_b)
        c_before = trial_count(words, rows, k_star)
        l_before = sum(1 << x for x in loads(rows, M0))
        best, bestval = None, None
        tot_phi, tot_c, tot_l, n, maxload = Fraction(0), 0, 0, 0, 0
        for row, (mult, _c) in order:
            val = phi(words, rows + [row], M0, k_star, H_b)
            ld = loads(rows + [row], M0)
            maxload = max(maxload, max(ld, default=0))
            tot_phi += mult * val
            tot_c += mult * trial_count(words, rows + [row], k_star)
            tot_l += mult * sum(1 << x for x in ld)
            n += mult
            if bestval is None or val < bestval:
                best, bestval = row, val
        rows.append(best)
        trace.append(dict(before=before, after=bestval, mean=tot_phi / n,
                          mean_c=Fraction(tot_c, n), c_before=c_before,
                          mean_l=Fraction(tot_l, n), l_before=l_before,
                          maxload=maxload))
    return rows, trace


# ------------------------------------------- codes (enc:def-codes, Part F)
import f1_codes  # noqa: E402


def code_cases(x, xp, w, rho):
    """{(sigma, e): number of valid codes of grade rho} for a test of two
    words of width w, the coefficient of a code being sigma 2^-e
    (enc:def-codes, enc:codes).  Mirrors the helper of check F1e."""
    lam = clog2(2 * w)
    out = {}
    for sg, rp in ((1, rho), (-1, rho - 1)):
        if rp == 0:
            continue
        if rp < w:
            deg = rp + lam
            m = f1_codes.irreducibles(deg)[0]
            cnt = sum(1 for xi in range(1 << deg)
                      if f1_codes.f_eval(x, w, xi, m)
                      == f1_codes.f_eval(xp, w, xi, m))
            if cnt:
                out[(sg, deg)] = out.get((sg, deg), 0) + cnt
        else:
            if x == xp:
                out[(sg, 0)] = out.get((sg, 0), 0) + 1
    return out


def code_denominator_bound(w, rho):
    """The largest denominator exponent of a code of grade rho."""
    lam = clog2(2 * w)
    best = 0
    for rp in (rho, rho - 1):
        if rp == 0:
            continue
        best = max(best, rp + lam if rp < w else 0)
    return best


def delta(x, xp, w, rho):
    """Delta_rho of lem:truncation, computed independently of the codes."""
    return f1_codes.delta_indep(x, xp, w, rho)


def conv(a, b):
    """Convolution of two case dicts {(sigma, e): count}."""
    out = {}
    for (s1, e1), n1 in a.items():
        for (s2, e2), n2 in b.items():
            k = (s1 * s2, e1 + e2)
            out[k] = out.get(k, 0) + n1 * n2
    return out
