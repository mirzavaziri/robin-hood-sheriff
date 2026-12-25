#!/usr/bin/env python3
"""Checks for "The Robin Hood and Sheriff game" (M. Mirzavaziri and D. Yaqubi).

Every claim below is recomputed from scratch and printed as PASS or FAIL against the value
stated in the paper. Python 3, standard library only.

Positions of the ruler game are partitions (multisets of piece lengths); a move splits one
part a >= 2 into b and a-b. Sets of target partitions are stored as bitmasks, so one pass over
the game tree gives, for every target at once, whether a player can force the outcome above
(Sheriff) or below (Robin Hood) it in the dominance order.

    python3 robin_hood_sheriff.py          # all checks (about 40 seconds)
    python3 robin_hood_sheriff.py --quick  # skips the k = 14 rows of Table 3 and the n = 31, k = 10 search
"""
import sys, time
from functools import lru_cache

T0 = time.time()
QUICK = '--quick' in sys.argv
RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print(('PASS' if ok else 'FAIL') + '  ' + name + (('   [' + detail + ']') if detail else ''), flush=True)


def section(title):
    print('\n== ' + title + '  (%.1f s)' % (time.time() - T0), flush=True)


def fmt(p):
    return '(' + ','.join(map(str, p)) + ')'


def fmts(ps):
    return '{' + ', '.join(fmt(p) for p in sorted(ps, reverse=True)) + '}'


# ---------------------------------------------------------------- partitions and dominance

def parts(n, k, mx=None):
    """Partitions of n into exactly k positive parts, decreasing."""
    mx = n if mx is None else mx
    if k == 0:
        return [()] if n == 0 else []
    if k == 1:
        return [(n,)] if 1 <= n <= mx else []
    out = []
    for a in range(min(n - k + 1, mx), 0, -1):
        if a * k < n:
            break
        for p in parts(n - a, k - 1, a):
            out.append((a,) + p)
    return out


def psums(v):
    s, out = 0, []
    for a in v:
        s += a
        out.append(s)
    return out


def dom(mu, la):
    """mu dominates la (same length, same sum): every partial sum of mu is >= that of la."""
    return all(a >= b for a, b in zip(psums(mu), psums(la)))


def meet(a, b):
    """Meet in the dominance order: pointwise minimum of partial sums."""
    m = [min(x, y) for x, y in zip(psums(a), psums(b))]
    return tuple(m[i] - (m[i - 1] if i else 0) for i in range(len(m)))


def masks(P):
    """up[i]: targets nu with P[i] <= nu; dn[i]: targets la with P[i] >= la (bitmasks over P)."""
    L = len(P[0])
    S = [psums(p) for p in P]
    up, dn = [], []
    # ge[i][t]: targets whose i-th partial sum is >= t ; le likewise
    ge, le = [], []
    for i in range(L):
        vals = sorted(set(s[i] for s in S))
        g, l = {}, {}
        for t in vals:
            mg = ml = 0
            for j, s in enumerate(S):
                if s[i] >= t:
                    mg |= 1 << j
                if s[i] <= t:
                    ml |= 1 << j
            g[t], l[t] = mg, ml
        ge.append(g)
        le.append(l)
    full = (1 << len(P)) - 1
    for s in S:
        u = d = full
        for i in range(L):
            u &= ge[i][s[i]]
            d &= le[i][s[i]]
        up.append(u)
        dn.append(d)
    return up, dn


def frontier_min(sets):
    return [v for v in sets if not any(u != v and dom(v, u) for u in sets)]


def frontier_max(sets):
    return [v for v in sets if not any(u != v and dom(u, v) for u in sets)]


# ---------------------------------------------------------------- the ruler game

def solve(n, k, robin_first=True, shave_only=True):
    """Returns (R set, S set, R frontier, S frontier) of the game on the ruler of length n with
    k pieces. robin_first: Gamma_R (else Gamma_S). shave_only: the Sheriff may only shave."""
    P = parts(n, k)
    idx = {p: i for i, p in enumerate(P)}
    up, dn = masks(P)
    full = (1 << len(P)) - 1

    def robin_to_move(pos):
        return ((len(pos) - 1) % 2 == 0) == robin_first

    def moves(pos, robin):
        out = set()
        prev = None
        for i, a in enumerate(pos):
            if a < 2 or a == prev:
                continue
            prev = a
            rest = pos[:i] + pos[i + 1:]
            bs = [1] if (shave_only and not robin) else range(1, a // 2 + 1)
            for b in bs:
                out.add(tuple(sorted(rest + (a - b, b), reverse=True)))
        return out

    memo = {}

    def go(pos):
        # returns (mask of nu Robin can force outcome <= nu, mask of la Sheriff can force outcome >= la)
        if pos in memo:
            return memo[pos]
        if len(pos) == k:
            i = idx[pos]
            res = (up[i], dn[i])
        else:
            robin = robin_to_move(pos)
            ch = [go(m) for m in moves(pos, robin)]
            if robin:
                r, s = 0, full
                for a, b in ch:
                    r |= a
                    s &= b
            else:
                r, s = full, 0
                for a, b in ch:
                    r &= a
                    s |= b
            res = (r, s)
        memo[pos] = res
        return res

    rm, sm = go((n,))
    Rset = [P[i] for i in range(len(P)) if rm >> i & 1]
    Sset = [P[i] for i in range(len(P)) if sm >> i & 1]
    return Rset, Sset, frontier_min(Rset), frontier_max(Sset)


def rs(k):
    return (k // 2, (k - 1) // 2)   # r = ceil((k-1)/2), s = floor((k-1)/2)


# ---------------------------------------------------------------- the offset game

def vectors(m, total, lo, hi, mx=None):
    """Decreasing integer vectors of length m, entries in [lo, hi], given sum."""
    mx = hi if mx is None else mx
    if m == 0:
        return [()] if total == 0 else []
    out = []
    for a in range(min(mx, hi), lo - 1, -1):
        if a * m < total:
            break
        if total - a < lo * (m - 1):
            continue
        for v in vectors(m - 1, total - a, lo, hi, a):
            out.append((a,) + v)
    return out


def solve_offset(r, s, j, W):
    """Offset game Omega(r, s, j). Robin Hood's new offsets are restricted to
    L*(-W) <= delta <= L*W for a pair with label L. Returns (R frontier, S frontier)."""
    k = r + s + 1
    lo, hi = -W - s, W
    P = vectors(r + 1, j - s, lo, hi)
    idx = {p: i for i, p in enumerate(P)}
    up, dn = masks(P)
    full = (1 << len(P)) - 1
    memo = {}

    def go(t, pairs):
        key = (t, pairs)
        if key in memo:
            return memo[key]
        if t == k - 1:
            v = tuple(sorted((d for _, d in pairs), reverse=True))
            i = idx.get(v)
            res = (up[i], dn[i]) if i is not None else (0, 0)
            memo[key] = res
            return res
        robin = t % 2 == 0
        kids = set()
        for i, (L, d) in enumerate(pairs):
            if i and pairs[i - 1] == (L, d):
                continue
            rest = pairs[:i] + pairs[i + 1:]
            if robin:
                if L < 2:
                    continue
                for L1 in range(1, L // 2 + 1):
                    L2 = L - L1
                    for d1 in range(-W * L1, W * L1 + 1):
                        d2 = d - d1
                        if -W * L2 <= d2 <= W * L2:
                            kids.add(tuple(sorted(rest + ((L1, d1), (L2, d2)))))
            else:
                kids.add(tuple(sorted(rest + ((L, d - 1),))))
        ch = [go(t + 1, c) for c in kids]
        if robin:
            a, b = 0, full
            for x, y in ch:
                a |= x
                b &= y
        else:
            a, b = full, 0
            for x, y in ch:
                a &= x
                b |= y
        memo[key] = (a, b)
        return memo[key]

    rm, sm = go(0, ((r + 1, j),))
    Rset = [P[i] for i in range(len(P)) if rm >> i & 1]
    Sset = [P[i] for i in range(len(P)) if sm >> i & 1]
    return sorted(frontier_min(Rset)), sorted(frontier_max(Sset)), Rset, Sset


# ================================================================ checks

section('Theorem 3.2 (shaving): restricting the Sheriff to shaves changes neither Sh nor R')
cnt = bad = 0
for k in range(2, 7):
    for n in range(k + 1, 17):
        for first in (True, False):
            a = solve(n, k, first, shave_only=False)
            b = solve(n, k, first, shave_only=True)
            cnt += 1
            if set(a[0]) != set(b[0]) or set(a[1]) != set(b[1]):
                bad += 1
check('Gamma_R and Gamma_S, 2 <= k <= 6, k < n <= 16: same Sh and R sets with and without the shave restriction',
      bad == 0, '%d games compared, %d differ' % (cnt, bad))

section('Lemma 3.3: every element of R(Gamma_R(n,k)) has at least s parts equal to 1')
bad = 0
cnt = 0
for k in range(2, 11):
    s = rs(k)[1]
    for n in range(k + 1, 25):
        R = solve(n, k)[0]
        cnt += 1
        if any(sum(1 for a in v if a == 1) < s for v in R):
            bad += 1
check('2 <= k <= 10, k < n <= 24', bad == 0, '%d games, %d exceptions' % (cnt, bad))

section('Theorem 3.4 (reduction): frontiers of Gamma_S(n,k) are those of Gamma_R(n-1,k-1) with a part 1 appended')
bad = cnt = 0
for k in range(2, 8):
    for n in range(k + 1, 19):
        a = solve(n, k, False, shave_only=False)
        b = solve(n - 1, k - 1, True, shave_only=False) if n - 1 > k - 1 else None
        if b is None:
            continue
        cnt += 1
        if set(a[3]) != set(p + (1,) for p in b[3]) or set(a[2]) != set(p + (1,) for p in b[2]):
            bad += 1
check('2 <= k <= 7, k < n <= 18 (all splits allowed to both players)', bad == 0, '%d pairs, %d differ' % (cnt, bad))


def v_k(n, k):
    """The partitions v_k(n) of Section 4."""
    if k == 1:
        return (n,)
    if (n, k) == (6, 5):
        return (2, 1, 1, 1, 1)
    if (n, k) == (7, 5):
        return (3, 1, 1, 1, 1)
    r = rs(k)[0]
    x, j = divmod(n, r + 1)
    T = {2: {0: (x, x), 1: (x + 1, x)},
         3: {0: (x, x - 1, 1), 1: (x + 1, x - 1, 1)},
         4: {0: (x, x, x - 1, 1), 1: (x + 1, x, x - 1, 1), 2: (x + 1, x, x, 1)},
         5: {0: (x, x, x - 2, 1, 1), 1: (x + 1, x, x - 2, 1, 1), 2: (x + 1, x, x - 1, 1, 1)}}
    return T[k][j]


section('Theorem 4.2: Gamma_R(n,k) has the saddle value v_k(n) for 1 <= k <= 5, n >= k+1')
NMAX = 40
bad = []
for k in range(1, 6):
    for n in range(k + 1, NMAX + 1):
        if k == 1:
            continue  # Gamma_R(n,1) has no move; its only outcome is (n) = v_1(n)
        _, _, Rf, Sf = solve(n, k)
        v = v_k(n, k)
        if Rf != [v] or Sf != [v]:
            bad.append((n, k))
check('2 <= k <= 5, k < n <= %d (k = 1 is trivial)' % NMAX, not bad, 'exceptions: %s' % bad if bad else '')
for n in (6, 7):
    _, _, Rf, Sf = solve(n, 5, shave_only=False)
    check('v_5(%d) = %s is the saddle value of Gamma_R(%d,5) (all splits)' % (n, fmt(v_k(n, 5)), n),
          Rf == [v_k(n, 5)] and Sf == [v_k(n, 5)], 'R %s, S %s' % (fmts(Rf), fmts(Sf)))

section('Corollary 4.3: D^-(n,k) and D^+(n,k) for 2 <= k <= 5 (all splits allowed)')
bad = []
for k in range(2, 6):
    for n in range(k + 1, 23):
        # D^-: Robin Hood's frontier in Gamma_R; the Sheriff forces the same partition from above
        Rr, Sr, Rfr, Sfr = solve(n, k, True, shave_only=False)
        # D^+: Sheriff's frontier in Gamma_S; Robin Hood forces the same partition from below
        Rs, Ss, Rfs, Sfs = solve(n, k, False, shave_only=False)
        vm = v_k(n, k)
        vp = v_k(n - 1, k - 1) + (1,)
        if not (Rfr == [vm] and Sfr == [vm] and Sfs == [vp] and Rfs == [vp]):
            bad.append((n, k))
check('D^-(n,k) = up-set of v_k(n), D^+(n,k) = down-set of v_{k-1}(n-1)+(1), both saddle values; k < n <= 22',
      not bad, 'exceptions: %s' % bad if bad else '')

section('Example 4.4: k = 3')
bad = []
for n in range(4, 41):
    Dm = set(solve(n, 3, True)[0])
    Dp = set(solve(n, 3, False)[1])
    a = ((n - 1 + 1) // 2, (n - 1) // 2, 1)
    b = ((n + 1) // 2, n // 2 - 1, 1)
    P = parts(n, 3)
    ok = Dp == {p for p in P if dom(a, p)} and Dm == {p for p in P if dom(p, b)}
    if n % 2 == 0:
        ok = ok and a == b and Dp & Dm == {a}
    else:
        m = n // 2
        ok = ok and a == (m, m, 1) and b == (m + 1, m - 1, 1) and dom(b, a) and a != b and not (Dp & Dm)
    if not ok:
        bad.append(n)
check('4 <= n <= 40: the two sets, their intersection for even n, disjointness for odd n', not bad,
      'exceptions: %s' % bad if bad else '')

section('Lemma 5.1 (window): Robin Hood can keep every part created by him in [x-s, x+1]')


def can_force_set(n, k, pred):
    """Can Robin Hood (moving first, Sheriff shaving) force the final partition into {pred}?"""
    @lru_cache(None)
    def go(pos):
        if len(pos) == k:
            return pred(pos)
        robin = (len(pos) - 1) % 2 == 0
        kids = set()
        for i, a in enumerate(pos):
            if a < 2:
                continue
            rest = pos[:i] + pos[i + 1:]
            for b in (range(1, a // 2 + 1) if robin else [1]):
                kids.add(tuple(sorted(rest + (a - b, b), reverse=True)))
        return any(go(c) for c in kids) if robin else all(go(c) for c in kids)
    return go((n,))


bad = []
cnt = 0
for k in range(3, 10):
    r, s = rs(k)
    for n in range(k + 1, 46):
        x = n // (r + 1)
        if x < s + 2:
            continue
        cnt += 1
        pred = lambda p, x=x, s=s: sum(1 for a in p if a == 1) == s and all(x - s <= a <= x + 1 for a in p if a > 1)
        if not can_force_set(n, k, pred):
            bad.append((n, k))
check('3 <= k <= 9, n <= 45, x >= s+2', not bad, '%d games%s' % (cnt, ', exceptions: %s' % bad if bad else ''))

section('Table 1 (offset game frontiers, k <= 12)')
TABLE = {
    3: [(0, -1), (1, -1)],
    4: [(0, 0, -1), (1, 0, -1), (1, 0, 0)],
    5: [(0, 0, -2), (1, 0, -2), (1, 0, -1)],
    6: [(0, 0, -1, -1), (1, 0, -1, -1), (1, 0, 0, -1), (1, 1, 0, -1)],
    7: [(0, 0, -1, -2), (1, 0, -1, -2), (1, 0, 0, -2), (1, 1, 0, -2)],
    8: [(0, 0, 0, -1, -2), (1, 0, 0, -1, -2), (1, 0, 0, 0, -2), (1, 1, 0, -1, -1), (1, 1, 0, 0, -1)],
    9: [(0, 0, 0, -1, -3), (1, 0, 0, -1, -3), (1, 0, 0, 0, -3), (1, 1, 0, -1, -2), (1, 1, 0, 0, -2)],
    10: [(0, 0, 0, 0, -2, -2), ([(1, 0, 0, 0, -2, -2)], [(1, 0, 0, -1, -1, -2)]), (1, 0, 0, 0, -1, -2),
         (1, 1, 0, 0, -1, -2), (1, 1, 0, 0, 0, -2), (1, 1, 1, 0, 0, -2)],
    11: [(0, 0, 0, 0, -2, -3), ([(1, 0, 0, 0, -2, -3)], [(1, 0, 0, -1, -1, -3)]), (1, 0, 0, 0, -1, -3),
         (1, 1, 0, 0, -1, -3), (1, 1, 0, 0, 0, -3), (1, 1, 1, 0, 0, -3)],
    12: [(0, 0, 0, 0, 0, -2, -3), (1, 0, 0, 0, -1, -1, -3),
         ([(1, 0, 0, 0, 0, -1, -3)], [(0, 0, 0, 0, 0, 0, -3), (1, 0, 0, 0, 0, -2, -2)]),
         ([(1, 1, 0, 0, 0, -2, -2)], [(1, 1, 0, 0, -1, -1, -2)]),
         ([(1, 1, 0, 0, 0, 0, -3), (1, 1, 1, 0, 0, -2, -2)], [(1, 1, 0, 0, 0, -1, -2)]),
         (1, 1, 1, 0, 0, -1, -2), (1, 1, 1, 1, 0, -1, -2)],
}
W1, W2 = 3, 4    # Robin Hood's offsets limited to |delta| <= W*L; the frontiers must not change from W1 to W2
OMEGA = {}
for k in range(3, 13):
    r, s = rs(k)
    for j in range(r + 1):
        want = TABLE[k][j]
        wR, wS = (sorted(want[0]), sorted(want[1])) if isinstance(want, tuple) and isinstance(want[0], list) else ([want], [want])
        Ra, Sa, RsetA, SsetA = solve_offset(r, s, j, W1)
        Rb, Sb, RsetB, SsetB = solve_offset(r, s, j, W2)
        OMEGA[(k, j)] = (Rb, Sb, RsetB, SsetB)
        check('k=%2d j=%d: R %s, S %s' % (k, j, fmts(wR), fmts(wS)),
              Rb == wR and Sb == wS and Ra == Rb and Sa == Sb,
              'computed R %s, S %s; stable from W=%d to W=%d: %s' % (fmts(Rb), fmts(Sb), W1, W2, Ra == Rb and Sa == Sb))
saddle = {k: all(OMEGA[(k, j)][0] == OMEGA[(k, j)][1] and len(OMEGA[(k, j)][0]) == 1 for j in range(rs(k)[0] + 1)) for k in range(3, 13)}
check('every class has a saddle value for k <= 9', all(saddle[k] for k in range(3, 10)))
nos = {k: sum(1 for j in range(rs(k)[0] + 1) if not (OMEGA[(k, j)][0] == OMEGA[(k, j)][1] and len(OMEGA[(k, j)][0]) == 1)) for k in (10, 11)}
check('k = 10 and k = 11: exactly one residue class without a saddle value', nos[10] == 1 and nos[11] == 1, str(nos))
np12 = [j for j in range(7) if len(OMEGA[(12, j)][0]) > 1 or len(OMEGA[(12, j)][1]) > 1]
check('k = 12: some frontiers are not principal', bool(np12), 'classes j = %s' % np12)
check('k <= 5: Table 1 agrees with Theorem 4.2 (x + offsets = v_k(n) for n = (r+1)x + j, x = 20)',
      all(tuple(20 + d for d in OMEGA[(k, j)][0][0]) + (1,) * rs(k)[1] == v_k((rs(k)[0] + 1) * 20 + j, k)
          for k in (3, 4, 5) for j in range(rs(k)[0] + 1)))

section('Theorem 6.1 (k = 12, n = 7x+4): the offset game Omega(6,5,4)')
tA, tB, tM = (1, 1, 0, 0, 0, 0, -3), (1, 1, 1, 0, 0, -2, -2), (1, 1, 0, 0, 0, -1, -2)
check('tau_A and tau_B are incomparable', not dom(tA, tB) and not dom(tB, tA))
check('tau_M is the meet of tau_A and tau_B', meet(tA, tB) == tM, 'meet = %s' % fmt(meet(tA, tB)))
x = 33
A, B, Mm = [tuple(x + d for d in t) + (1,) * 5 for t in (tA, tB, tM)]
check('for x = 33, A and B are incomparable partitions of 7x+4 and M is their meet',
      not dom(A, B) and not dom(B, A) and meet(A, B) == Mm and sum(A) == 7 * x + 4)
check('x >= 33 is the condition x - 3 > 6*4 + 5 of Lemma 5.4', min(y for y in range(100) if y - 3 > 6 * 4 + 5) == 33)
RsetW = set(OMEGA[(12, 4)][2])
check('Robin Hood can force tau_A in Omega(6,5,4)', tA in RsetW)
check('Robin Hood can force tau_B in Omega(6,5,4)', tB in RsetW)
check('Robin Hood cannot force tau_M in Omega(6,5,4) (offsets |delta| <= 4L)', tM not in RsetW)
# the paper's finite search: prune offsets outside [L*min(tau), L*max(tau) + remaining shaves]; we use a wide box instead
Rw = solve_offset(6, 5, 4, 6)[2]
check('... and still cannot with offsets |delta| <= 6L', tM not in set(Rw) and tA in set(Rw) and tB in set(Rw))

section('Remark after Theorem 6.1 (k = 10, n = 6x+1)')
t1, t2 = (1, 0, 0, 0, -2, -2), (1, 0, 0, -1, -1, -2)
R10, S10 = set(OMEGA[(10, 1)][2]), set(OMEGA[(10, 1)][3])
check('Omega(5,4,1): Robin Hood can force (1,0,0,0,-2,-2)', t1 in R10)
check('Omega(5,4,1): Robin Hood cannot force (1,0,0,-1,-1,-2)', t2 not in R10)
check('Omega(5,4,1): the Sheriff can force (1,0,0,-1,-1,-2) from above', t2 in S10)
check('x >= 22 is the condition x - 2 > 5*3 + 4 of Lemma 5.4', min(y for y in range(100) if y - 2 > 5 * 3 + 4) == 22)
if not QUICK:
    _, _, Rf, Sf = solve(31, 10)
    check('Gamma_R(31,10) has no saddle value (direct search of the full game)', not (Rf == Sf and len(Rf) == 1),
          'R %s, S %s' % (fmts(Rf), fmts(Sf)))

section('Section 6: Gamma_R(17,8)')
_, _, Rf, Sf = solve(17, 8, shave_only=False)
check("Robin Hood's frontier of Gamma_R(17,8) is {(4,4,2,2,2,1,1,1), (4,3,3,3,1,1,1,1)} (all splits)",
      sorted(Rf) == sorted([(4, 4, 2, 2, 2, 1, 1, 1), (4, 3, 3, 3, 1, 1, 1, 1)]), fmts(Rf))
check('the two are incomparable', not dom((4, 4, 2, 2, 2, 1, 1, 1), (4, 3, 3, 3, 1, 1, 1, 1)) and not dom((4, 3, 3, 3, 1, 1, 1, 1), (4, 4, 2, 2, 2, 1, 1, 1)))
small = []
for k in range(2, 11):
    for n in range(k + 1, 18):
        _, _, Rf, Sf = solve(n, k)
        if len(Rf) > 1 or len(Sf) > 1:
            small.append((n, k))
check('(17,8) is the smallest non-principal frontier (all n <= 17)', small == [(17, 8)], str(small))
check('all classes of Omega(4,3,j) have saddle values', all(OMEGA[(8, j)][0] == OMEGA[(8, j)][1] and len(OMEGA[(8, j)][0]) == 1 for j in range(5)))

section('Table 2: non-principal frontiers of Gamma_R(n,k) for small n')
RANGES = [(range(2, 11), range(3, 31), [(17, 8), (23, 10), (29, 10)], [(21, 10)]),
          ([12], range(24, 35), [(29, 12), (30, 12), (32, 12)], [(27, 12)])]
if not QUICK:
    RANGES.append(([14], range(30, 41), [(30, 14), (36, 14), (37, 14), (38, 14), (39, 14)], [(32, 14), (35, 14)]))
FR = {}
for ks, ns, wantR, wantS in RANGES:
    gotR, gotS = [], []
    t = time.time()
    for k in ks:
        for n in ns:
            if n <= k:
                continue
            _, _, Rf, Sf = solve(n, k)
            FR[(n, k)] = (Rf, Sf)
            if len(Rf) > 1:
                gotR.append((n, k))
            if len(Sf) > 1:
                gotS.append((n, k))
    label = 'k in %d..%d, n in %d..%d' % (min(ks), max(ks), min(ns), max(ns))
    check(label + ": Robin Hood's non-principal frontiers %s" % wantR, gotR == wantR, 'computed %s, %.0f s' % (gotR, time.time() - t))
    check(label + ": Sheriff's non-principal frontiers %s" % wantS, gotS == wantS, 'computed %s' % gotS)
if not QUICK:
    want = sorted([(7, 5, 4, 4, 4, 4, 4) + (1,) * 7, (6, 5, 5, 5, 4, 3, 3, 2) + (1,) * 6, (5, 5, 5, 5, 5, 4, 3) + (1,) * 7])
    check("Robin Hood's frontier at (39,14) has the three listed elements", sorted(FR[(39, 14)][0]) == want, fmts(FR[(39, 14)][0]))
    check('... one of them has one more part 1 than the others',
          sorted(sum(1 for a in p if a == 1) for p in want) == [6, 7, 7])
check('Theorem 3.4: (21,10) gives a non-principal D^+(22,11)',
      len(solve(22, 11, False, shave_only=True)[3]) > 1)

section('Information only (not a check): where Gamma_R(n,k) starts to follow the offset game')
# The paper says computations suggest periodicity sets in at about n = 2k+2. For each k we print the least n0
# such that for every n >= n0 up to the bound the frontiers of Gamma_R(n,k) equal x (+) the frontiers of Omega.
for k in range(3, 11):
    r, s = rs(k)
    first = None
    for n in range(30, k, -1):
        x, j = divmod(n, r + 1)
        Rf, Sf = FR.get((n, k)) or solve(n, k)[2:]
        Ro, So = OMEGA[(k, j)][0], OMEGA[(k, j)][1]
        lift = lambda T: sorted(tuple(sorted([x + d for d in t] + [1] * s, reverse=True)) for t in T)
        if sorted(Rf) == lift(Ro) and sorted(Sf) == lift(So):
            first = n
        else:
            break
    print('INFO  k=%2d: frontiers equal x (+) Omega for %s <= n <= 30 (2k+2 = %d)' % (k, first, 2 * k + 2))

el = time.time() - T0
print('\n%d checks, %d passed, %d failed, %.0f s' % (len(RESULTS), sum(RESULTS), len(RESULTS) - sum(RESULTS), el))
sys.exit(0 if all(RESULTS) else 1)
