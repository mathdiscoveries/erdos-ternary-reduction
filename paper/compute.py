"""Hermetic verifier for erdos-ternary-reduction (Draft 7).

Recomputes from first principles, with the Python standard library only
and no file reads, the tables, the finite checks of Proposition 7 and the
safe-rounded exponents, and emits the values the manuscript typesets
through ``ouropen_emit``, in the following suites:

1. Exact base-3 expansions of 2^0, 2^2, 2^8, 2^9, 2^10 and the exponents
   n <= NMAX with 2^n 2-free.
2. Tail sets R_t (t <= TMAX) from the lift tree: sizes, parity, bijection
   onto the 2-free units F_t, 2^(u_k) = 1 + 3^k mod 3^(k+1), brute force for
   small t, and a planted bijection failure.
3. Proposition 4: the Fejer mean-square identity, a planted unweighted
   failure, kappa_t(d) = nu_t(d) + nu_t(u_t - d), kappa_t(2) = Fib(t),
   kappa_t(8) against a carry automaton, and the cyclic Fourier identity.
4. Proposition 2: head arcs and measures, majorant cases for R_t and an
   adversarial head subset, planted omitted-W violations, and a planted
   rational alpha.
5. Lemma 6(3) recursion, Proposition 5 lift scaling, psi(k), M_t, MS_t and
   the Riesz-product L_1(k) with its Parseval check.
6. Thresholds and exponents of Theorem 1 with safe rounding, computed with
   PREC-digit working precision, and the Box 1 snippet of the manuscript
   (verbatim in ``box1_snippet``).

Discrete Fourier transforms use ``dft``, a sparse mixed-radix (2 and 3)
transform. Every element of R_t is even and each residue keeps two of its
three lifts, so the transform of a tail-set indicator follows the lift tree
and costs O(u_t) operations instead of O(u_t |R_t|).
"""

# Standard Library
import cmath
from collections import Counter
from decimal import Decimal
from decimal import getcontext
from decimal import ROUND_CEILING
from decimal import ROUND_FLOOR
from decimal import ROUND_HALF_EVEN
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter

TMAX = 14
HMAX = 1024
PREC = 60
NMAX = 1000
BRUTE_TMAX = 6
FEJER_TS = (6, 12)
FEJER_HS = (8, 64)
KAPPA_FULL_TMAX = 8
LIFT_KMAX = 11
MS_TLO = 11
RIESZ_MLO = 6
EULER_GAMMA = 0.5772156649015329
KAPPA_DS = (2, 4, 6, 8, 10, 12, 14, 16, 100, 1000, 10**4, 10**5, 10**6)
TWO_PI_I = 2j * math.pi


def u(t):
    return 2 * (3 ** (t - 1))


def to_base3(n):
    if n == 0:
        return '0'
    digs = []
    while n > 0:
        n, r = divmod(n, 3)
        digs.append(str(r))
    return ''.join(reversed(digs))


def two_free(y, k):
    for _ in range(k):
        if y % 3 == 2:
            return False
        y //= 3
    return True


def free_units(t):
    """F_t: units digit 1 and ternary digits 2..t in {0, 1}."""
    out = [1]
    for m in range(1, t):
        out += [x + 3 ** m for x in out]
    return sorted(out)


def alpha_decimal(prec):
    getcontext().prec = prec
    return Decimal(2).ln() / Decimal(3).ln()


def frac_mul(m, adec):
    """The fractional part {m alpha} from the PREC-digit alpha, as a float."""
    x = m * adec
    return float(x - int(x))


def cut_dec(x, places):
    """Truncate a Decimal toward minus infinity at `places` decimals."""
    return str(x.quantize(Decimal(1).scaleb(-places), rounding=ROUND_FLOOR))


def sci_tex(x, digits=2):
    """Render a positive float as `m.mm \\times 10^{e}` for LaTeX."""
    mant, expo = f'{x:.{digits}e}'.split('e')
    return f'{mant} \\times 10^{{{int(expo)}}}'


def group(n):
    """Group digits with LaTeX `{,}` from four digits on (table style)."""
    s = str(n)
    if len(s) < 4:
        return s
    parts = []
    while s:
        parts.append(s[-3:])
        s = s[:-3]
    return '{,}'.join(reversed(parts))


def build_tail_tree(tmax):
    sets = {1: [0]}
    lone = True
    for t in range(1, tmax):
        mod = 3 ** (t + 1)
        p3 = 3 ** t
        step = u(t)
        nxt = []
        for r in sets[t]:
            keep = [r + i * step for i in range(3)
                    if (pow(2, r + i * step, mod) // p3) % 3 != 2]
            lone &= (len(keep) == 2)
            nxt.extend(keep)
        sets[t + 1] = sorted(nxt)
    return sets, lone


def onto_units(rs, t):
    mod = 3 ** t
    units = set(free_units(t))
    image = {pow(2, r, mod) for r in rs}
    return (image == units and len(image) == len(rs)
            and all(0 <= r < u(t) for r in rs))


def twiddles(n, i, cache):
    """The list e(i j / n) for 0 <= j < n, cached per (n, i)."""
    key = (n, i)
    if key not in cache:
        if i == 1:
            cache[key] = [cmath.exp(TWO_PI_I * j / n) for j in range(n)]
        else:
            base = twiddles(n, 1, cache)
            cache[key] = [base[(i * j) % n] for j in range(n)]
    return cache[key]


def dft(weights, n, cache=None):
    """X(j) = sum_m w_m e(j m / n) for 0 <= j < n, by sparse radix 2 and 3.

    `weights` maps residues m in [0, n) to numbers and n is a product of
    2s and 3s. Writing m = i + p m' with p the smallest prime of n gives
    X(j) = sum_i e(i j / n) X_i(j mod n / p), and an empty residue class is
    skipped, so a lift-tree indicator costs O(n). Returns None when all
    weights vanish.
    """
    if cache is None:
        cache = {}
    if not weights:
        return None
    if n == 1:
        return [complex(sum(weights.values()))]
    p = 2 if n % 2 == 0 else 3
    sub = n // p
    parts = [{} for _ in range(p)]
    for m, w in weights.items():
        parts[m % p][m // p] = w
    out = None
    for i, part in enumerate(parts):
        kid = dft(part, sub, cache)
        if kid is None:
            continue
        ext = kid * p
        if i:
            ext = [z * x for z, x in zip(twiddles(n, i, cache), ext)]
        out = ext if out is None else [a + b for a, b in zip(out, ext)]
    return out


def indicator(rs):
    return {r: 1 for r in rs}


def weyl_sums(xs, hmax):
    """W(h) = sum_x e(h x) for 0 <= h <= hmax, by the power recurrence."""
    zs = [cmath.exp(TWO_PI_I * x) for x in xs]
    ps = [1 + 0j] * len(zs)
    out = []
    for _ in range(hmax + 1):
        out.append(sum(ps))
        ps = [p * z for p, z in zip(ps, zs)]
    return out


def fejer_kernel(x, hh):
    s = math.sin(math.pi * x)
    if abs(s) < 1e-12:
        return float(hh + 1)
    num = math.sin(math.pi * (hh + 1) * x)
    return (num * num) / ((hh + 1) * s * s)


def autocorr(rs):
    """Non-cyclic nu(d) = #{r, r' in R : r' - r = d} for d >= 0."""
    srt = sorted(rs)
    nu = Counter(b - a for i, a in enumerate(srt) for b in srt[i + 1:])
    nu[0] = len(srt)
    return nu


def cyclic_from_nu(nu, n):
    """kappa(d) = nu(d) + nu(n - d) for 1 <= d < n and kappa(0) = nu(0)."""
    kap = Counter()
    for d, c in nu.items():
        kap[d] += c
        if d:
            kap[n - d] += c
    return kap


def nu_at(rs, rset, d):
    return sum(1 for r in rs if r + d in rset)


def kappa_direct(t, ds):
    mod = 3 ** t
    fx = free_units(t)
    fset = set(fx)
    out = {}
    for d in ds:
        g = pow(2, d, mod)
        out[d] = sum(1 for x in fx if (x * g) % mod in fset)
    return out


def carry_automaton_counts(m, tmax):
    """Level-t unit counts c_m(t) for a multiplier m = 1 mod 3 via a carry DFA.

    A state is the carry into the next ternary place when multiplying x
    (digits in {0, 1}, units digit 1) by m; a digit is allowed when the
    product digit avoids 2.
    """
    assert m % 3 == 1
    counts = [1]
    dist = {m // 3: 1}
    for _ in range(2, tmax + 1):
        nxt = {}
        for c, ways in dist.items():
            for dig in (0, 1):
                val = m * dig + c
                if val % 3 != 2:
                    nxt[val // 3] = nxt.get(val // 3, 0) + ways
        dist = nxt
        counts.append(sum(dist.values()))
    return counts


def head_arcs(t2):
    """Disjoint arcs [log_3 d, log_3 (d + 2)) - (t2 - 1) for t2 >= 2."""
    ln3 = math.log(3.0)
    ds = [1]
    for _ in range(t2 - 2):
        ds = [3 * d + b for d in ds for b in (0, 1)]
    ds = [3 * d for d in ds]
    return [(math.log(d) / ln3 - (t2 - 1), math.log(d + 2) / ln3 - (t2 - 1))
            for d in ds]


def head_mask(xs, arcs):
    return [any(lo <= x < hi or abs(x - lo) < 1e-8 or abs(x - hi) < 1e-8
                for lo, hi in arcs) for x in xs]


def majorant_bound(n_set, w_abs, q, j_arcs, hh):
    tail = 2.0 * j_arcs * sum((1.0 / (hh + 1.0) + 1.0 / (math.pi * h))
                              * w_abs[h] for h in range(1, hh + 1))
    main_only = n_set * (q + j_arcs / (hh + 1.0))
    return main_only + tail, main_only


def char_sum_exact(rs, j, n):
    return sum(cmath.exp(TWO_PI_I * ((j * r) % n) / n) for r in rs)


def lift_recursion_gap(sets, k):
    """Max gap in Lemma 6(3) over all j in [0, u_(k+1)) with 3 nmid j."""
    n = u(k + 1)
    cache = {}
    s_next = dft(indicator(sets[k + 1]), n, cache)
    mod = 3 ** (k + 1)
    p3 = 3 ** k
    dig = {r: (pow(2, r, mod) // p3) % 3 for r in sets[k]}
    gap = 0.0
    for a in (1, 2):
        wgt = {r: cmath.exp(-TWO_PI_I * a * dig[r] / 3) for r in sets[k]}
        rhs = dft(wgt, n, cache)
        lead = -cmath.exp(TWO_PI_I * 2 * a / 3)
        gap = max(gap, max(abs(s_next[j] - lead * rhs[j])
                           for j in range(a, n, 3)))
    return gap / len(sets[k])


def primitive_max(rs, n):
    """max |S(j)| over 0 <= j < n with 3 nmid j, for an even set rs.

    S(j) = sum_r e(j r / n) depends only on j mod n/2 because every r is
    even, so one transform of length n/2 covers all j.
    """
    half = n // 2
    spec = dft({r // 2: 1 for r in rs}, half)
    js = range(half) if half % 3 == 0 else range(n)
    return max(abs(spec[j % half]) for j in js if j % 3)


def riesz_levels(kmax):
    """L_1(k) and L_2(k) of prod_{j <= k} 2|cos(pi (xi mod 3^j) / 3^j)|.

    The product over xi mod 3^k is built digit by digit: the value at
    rho + c 3^(k-1) is the value at rho times the new factor. L_1 sums over
    3 nmid xi and L_2 sums the squares over all xi.
    """
    vals = [1.0]
    out = {}
    for k in range(1, kmax + 1):
        pk = 3 ** k
        prev = 3 ** (k - 1)
        l1 = l2 = 0.0
        nxt = []
        for c in range(3):
            off = c * prev
            block = [v * 2.0 * abs(math.cos(math.pi * (rho + off) / pk))
                     for rho, v in enumerate(vals)]
            l1 += sum(x for rho, x in enumerate(block) if (rho + off) % 3)
            l2 += sum(x * x for x in block)
            if k < kmax:
                nxt += block
        out[k] = (l1, l2)
        vals = nxt
    return out


def box1_snippet():
    """Box 1 of the manuscript; every non-comment line is verbatim."""
    a = math.log(2) / math.log(3); L = 1 / a
    kappa, c = 13.3, 0.5             # Lagarias's exponent and Psi(1/2)
    d_star = L * c / ((kappa + 1) * (L + c))
    b_star = a - a * (1 - a) * d_star
    assert 0.0265 < d_star < 0.0266
    assert 0.6247 < b_star < 0.6248  # safe exponent 0.6248
    R3 = [r for r in range(18) if all(
        (pow(2, r, 27) // 3**j) % 3 != 2 for j in range(3))]
    assert R3 == [0, 2, 6, 8]        # |R_3| = 2^(3-1) = 4
    return d_star, b_star, R3


def suite_witnesses(e):
    print('=== Suite 1: Exact Small Ternary Expansions ===')
    for n in (0, 2, 8, 9, 10):
        s = to_base3(1 << n)
        print(f'  2^{n:2d} = {1 << n:4d} = ({s})_3  '
              f'[2-free={"2" not in s}, count_2={s.count("2")}]')
    e.check('pow0_2free', to_base3(1) == '1')
    e.emit('b3_pow2', to_base3(1 << 2), note='Base-3 digits of 2^2')
    e.emit('pow8', 1 << 8, note='2^8')
    e.emit('b3_pow8', to_base3(1 << 8), note='Base-3 digits of 2^8')
    e.emit('pow9', 1 << 9, note='2^9')
    e.emit('b3_pow9', to_base3(1 << 9), note='Base-3 digits of 2^9')
    e.emit('twos_pow9', to_base3(1 << 9).count('2'),
           note='Number of digits 2 in (2^9)_3')
    s10 = to_base3(1 << 10)
    tail_len = len(s10) - len(s10.rstrip('01'))
    head_len = len(s10) - len(s10.lstrip('01'))
    e.check('pow10_tail_head', (tail_len, head_len) == (1, 4))
    free = [n for n in range(NMAX + 1) if '2' not in to_base3(1 << n)]
    e.check('two_free_upto_nmax', free == [0, 2, 8], str(free))
    e.emit('nmax', NMAX, note='input_param: largest exponent scanned')
    print(f'  2^10 tail length = {tail_len}, head length = {head_len}; '
          f'exponents n <= {NMAX} with 2^n 2-free: {free}')


def suite_tail_sets(e):
    print(f'\n=== Suite 2: Tail Sets R_t and Lemma 6 (t = 1..{TMAX}) ===')
    sets, lone = build_tail_tree(TMAX)
    e.check('lift_tree_two_of_three', lone)
    sizes = [len(sets[t]) for t in range(1, TMAX + 1)]
    e.check('card_R', sizes == [2 ** (t - 1) for t in range(1, TMAX + 1)])
    e.check('R_even', all(r % 2 == 0 for t in sets for r in sets[t]))
    e.check('order_lift', all(pow(2, u(k), 3 ** (k + 1)) == 1 + 3 ** k
                              for k in range(1, TMAX + 1)))
    for t in range(1, BRUTE_TMAX + 1):
        brute = [r for r in range(u(t)) if two_free(pow(2, r, 3 ** t), t)]
        e.check(f'brute_R{t}', sets[t] == brute)
        units = [x for x in range(1, 3 ** t, 3) if two_free(x, t)]
        e.check(f'brute_F{t}', free_units(t) == units)
    e.check('bijection_F', all(onto_units(sets[t], t)
                               for t in range(1, TMAX + 1)))
    moved = sets[4][:-1] + [sets[4][-1] + 2]
    e.check('plant_bijection_caught', not onto_units(moved, 4))
    e.emit('tmax', TMAX, note='input_param: largest tail depth')
    e.emit('brute_tmax', BRUTE_TMAX, note='input_param: brute-force depth')
    e.emit('R_tmax_size', len(sets[TMAX]), note='|R_14|')
    e.emit('R4_list', ', '.join(str(r) for r in sets[4]), note='R_4')
    e.emit('plant_shift_from', sets[4][-1], note='Largest element of R_4')
    e.emit('plant_shift_to', moved[-1], note='Planted shifted element')
    print(f'  |R_t| for t=1..{TMAX}: {sizes}')
    print(f'  R_1={sets[1]}, R_2={sets[2]}, R_3={sets[3]}, '
          f'R_4={sets[4]} (u_4={u(4)})')
    print(f'  [plant caught] R_4 last element {sets[4][-1]} -> '
          f'{moved[-1]} fails bijection onto F_4')
    return sets


def weyl_table(sets, adec):
    """W_t(h) for 6 <= t <= TMAX and 0 <= h <= HMAX, with {r alpha}."""
    xs = {t: [frac_mul(r, adec) for r in sets[t]]
          for t in range(FEJER_TS[0], TMAX + 1)}
    ws = {t: weyl_sums(xs[t], HMAX) for t in xs}
    return xs, ws


def suite_bridge(e, sets, adec, ws):
    print('\n=== Suite 3: Proposition 4 (Fejer Bridge, Autocorrelation) ===')
    worst, plant_min = 0.0, math.inf
    nus = {}
    for t in range(FEJER_TS[0], FEJER_TS[1] + 1):
        rs = sets[t]
        nu = nus[t] = autocorr(rs)
        xd = {d: frac_mul(d, adec) for d in nu if d}
        w = ws[t]
        for hh in FEJER_HS:
            sq = [abs(w[h]) ** 2 for h in range(1, hh + 1)]
            lhs = float(len(rs) ** 2) + 2.0 * sum(
                (1.0 - h / (hh + 1.0)) * sq[h - 1] for h in range(1, hh + 1))
            rhs = (float(nu[0] * (hh + 1))
                   + 2.0 * sum(c * fejer_kernel(xd[d], hh)
                               for d, c in nu.items() if d))
            worst = max(worst, abs(lhs - rhs) / lhs)
            bare = float(len(rs) ** 2) + 2.0 * sum(sq)
            plant_min = min(plant_min, abs(bare - rhs) / bare)
    e.check('fejer_identity', worst <= 1e-8)
    e.check('plant_fejer_caught', plant_min > 1e-4)
    e.emit('fejer_err', f'{worst:.2e}', tex=sci_tex(worst),
           note='Max relative gap in the Fejer identity')
    e.emit('fejer_plant', f'{plant_min:.2e}', tex=sci_tex(plant_min),
           note='Min relative gap with Fejer weights dropped')
    e.emit('fejer_tlo', FEJER_TS[0], note='input_param: Fejer t range')
    e.emit('fejer_thi', FEJER_TS[1], note='input_param: Fejer t range')
    e.emit('fejer_H1', FEJER_HS[0], note='input_param: Fejer degree')
    e.emit('fejer_H2', FEJER_HS[1], note='input_param: Fejer degree')
    print(f'  Fejer identity (t={FEJER_TS[0]} to {FEJER_TS[1]}, '
          f'H={FEJER_HS}): max relative gap = {worst:.2e}')
    print(f'  [plant caught] Fejer weights dropped: min relative gap = '
          f'{plant_min:.2e}')

    fib = [1, 1]
    while len(fib) < TMAX:
        fib.append(fib[-1] + fib[-2])
    auto8 = carry_automaton_counts(2 ** 8, TMAX)
    kap2, kap8 = [], []
    cyc_worst = 0.0
    for t in range(1, TMAX + 1):
        n = u(t)
        rs = sets[t]
        rset = set(rs)

        def kap_at(d):
            d %= n
            if d == 0:
                return len(rs)
            return nu_at(rs, rset, d) + nu_at(rs, rset, n - d)

        if t <= KAPPA_FULL_TMAX:
            ds = range(n)
        else:
            ds = [d for d in KAPPA_DS if d < n]
        direct = kappa_direct(t, ds)
        e.check(f'kappa_wrap_t{t}', all(direct[d] == kap_at(d) for d in ds))
        kap2.append(kap_at(2))
        kap8.append(kap_at(8))
        if t <= FEJER_TS[1]:
            nu = nus.get(t) or autocorr(rs)
            kap = cyclic_from_nu(nu, n)
            e.check(f'kappa_odd_t{t}', all(d % 2 == 0 for d in kap))
            cache = {}
            spec = dft(indicator(rs), n, cache)
            tk = dft(dict(kap), n, cache)
            gap = max(abs(y.real - abs(x) ** 2) for x, y in zip(spec, tk))
            cyc_worst = max(cyc_worst, gap / (len(rs) ** 2))
    e.check('kappa2_fib', kap2 == fib)
    e.check('kappa8_automaton', kap8 == auto8)
    e.check('cyclic_fourier', cyc_worst <= 1e-8)
    e.emit('fib_tmax', kap2[-1], note='kappa_14(2) = Fib_14')
    print(f'  Wrap identity kappa_t(d) = nu_t(d) + nu_t(u_t - d): all d for '
          f't <= {KAPPA_FULL_TMAX}, d in {KAPPA_DS} below u_t for t <= '
          f'{TMAX}')
    print(f'  kappa_t(2) == Fibonacci F_t (t = 1 to {TMAX}): {kap2}')
    print(f'  kappa_t(8) == carry-automaton c_256(t) (t = 1 to {TMAX}): {kap8}')
    print(f'  Cyclic Fourier |S_t(j)|^2 identity (all j, t <= '
          f'{FEJER_TS[1]}): max gap = {cyc_worst:.2e} of |R_t|^2')


def suite_majorant(e, sets, xs, ws):
    print('\n=== Suite 4: Proposition 2 (Majorant Bound and Plants) ===')
    for t2 in (2, 3, 4, 5):
        arcs = head_arcs(t2)
        q = sum(hi - lo for lo, hi in arcs)
        cap = 0.92 * ((2.0 / 3.0) ** (t2 - 1))
        e.check(f'arcs_t2_{t2}', len(arcs) == 2 ** (t2 - 2) and q <= cap)
        print(f'  t2={t2}: J={len(arcs):2d}, q(t2)={q:.6f} <= '
              f'0.92*(2/3)^{t2 - 1} = {cap:.6f}')
    viol = sub_viol = plant_viol = plant_cases = total_cases = 0
    pairs = 0
    max_z = 0.0
    best_t14 = {}
    for t in range(6, TMAX + 1, 2):
        n_set = len(sets[t])
        w_abs = [abs(w) for w in ws[t]]
        for t2 in (2, 3, 4, 5):
            arcs = head_arcs(t2)
            j_arcs = len(arcs)
            q = sum(hi - lo for lo, hi in arcs)
            mask = head_mask(xs[t], arcs)
            n_in = sum(mask)
            rq = n_set * q
            pairs += 1
            max_z = max(max_z, abs(n_in - rq) / math.sqrt(rq))
            sub = [x for x, keep in zip(xs[t], mask) if keep]
            w_sub = [abs(w) for w in weyl_sums(sub, HMAX)]
            best = math.inf
            for hh in (4, 16, 64, 256, HMAX):
                bnd, _ = majorant_bound(n_set, w_abs, q, j_arcs, hh)
                viol += int(n_in > bnd)
                best = min(best, bnd)
                b_sub, m_sub = majorant_bound(len(sub), w_sub, q, j_arcs, hh)
                sub_viol += int(len(sub) > b_sub)
                if q + j_arcs / (hh + 1.0) < 1.0:
                    plant_cases += 1
                    plant_viol += int(len(sub) > m_sub)
                total_cases += 1
            if t == TMAX:
                best_t14[t2] = (n_in, rq, best, best / n_set)
    e.check('majorant_no_violations', viol == 0 and sub_viol == 0)
    e.check('plant_majorant_caught', plant_viol == plant_cases > 0)
    best_ratio = min(v[3] for v in best_t14.values())
    best_t2 = sorted(t2 for t2, v in best_t14.items()
                     if f'{v[3]:.2f}' == f'{best_ratio:.2f}')
    e.check('best_ratio_t2', best_t2 == [3, 4], str(best_t2))
    e.emit('maj_cases', total_cases, note='Majorant cases (t, t2, H)')
    e.emit_ratio('maj_plant', plant_viol, plant_cases, sep='/',
                 note='Planted omitted-W violations')
    e.emit('zpairs', pairs, note='Pairs (t, t2) for head-count z-scores')
    e.emit('max_z', f'{max_z:.2f}', note='Max Poisson z-score')
    e.emit('best_ratio', f'{best_ratio:.2f}',
           note='Best majorant bound at t = 14 as a fraction of |R_14|')
    print(f'  Majorant checks: {total_cases} cases, {viol} violations (R_t), '
          f'{sub_viol} violations (adversarial subset)')
    print(f'  [plant caught] W_t term dropped: {plant_viol}/{plant_cases} '
          f'adversarial cases violated')
    print(f'  Max Poisson z-score across {pairs} (t,t2) pairs: {max_z:.2f}')
    for t2, (n_in, rq, best, ratio) in best_t14.items():
        print(f'    t={TMAX}, t2={t2}: N={n_in:4d}, q|R|={rq:6.1f}, '
              f'best bound={best:6.1f} ({ratio:.2f} |R|)')

    plant = Fraction(11, 18)
    want = 2.0 * math.cos(2.0 * math.pi / 9.0) / 4.0
    num, den = plant.numerator, plant.denominator
    locked = all(
        abs(abs(sum(cmath.exp(TWO_PI_I * ((num * r) % den) / den)
                    for r in sets[t])) / len(sets[t]) - want) < 1e-9
        for t in range(3, TMAX + 1))
    e.check('plant_rational_alpha_caught', locked)
    e.emit('plant_alpha', f'{num}/{den}',
           note='input_param: planted rational alpha')
    e.emit('plant_alpha_val', f'{want:.6f}',
           note='Locked |W_t(1)|/|R_t| under the rational plant')
    print(f'  [plant caught] rational alpha={plant}: |W_t(1)|/|R_t| = '
          f'{want:.6f} for all t = 3 to {TMAX}')


def empirical_rows(sets, ws, adec, e):
    """Emit psi(k), M_t, MS_t and the rows of the empirical table."""
    psi = {}
    psi_ref = {}
    for k in range(1, TMAX + 1):
        n = u(k)
        psi[k] = primitive_max(sets[k], n) / len(sets[k])
        if k >= 4:
            prim_count = float(n - (n + 2) // 3)
            psi_ref[k] = math.sqrt(
                (math.log(prim_count / 2.0) + EULER_GAMMA) / len(sets[k]))
    weyl = {}
    for t in range(6, TMAX + 1):
        n = len(sets[t])
        w = ws[t]
        top = max(range(1, HMAX + 1), key=lambda h: abs(w[h]))
        ref = math.sqrt((math.log(float(HMAX)) + EULER_GAMMA) / n)
        ms = []
        for hh in (FEJER_HS[1], HMAX):
            ms.append(2.0 / (hh * n) * sum((1.0 - h / (hh + 1.0))
                                           * abs(w[h]) ** 2
                                           for h in range(1, hh + 1)))
        weyl[t] = (abs(w[top]) / n, top, ref, ms[0], ms[1])

    print('  k  |R_k|  u_k        psi(k)   |R_k|^(-1/2)  ref_k   psi/ref')
    for k in range(1, TMAX + 1):
        tail = (f'{psi_ref[k]:.4f}  {psi[k] / psi_ref[k]:.3f}' if k >= 4
                else '-       -')
        print(f'  {k:2d} {len(sets[k]):5d}  {u(k):9d}  {psi[k]:.4f}   '
              f'{len(sets[k]) ** -0.5:.4f}        {tail}')
    print('  t  |R_t|   M_t (at h)    ref_H   M/ref   MS(64)  MS(H)')
    for t in range(6, TMAX + 1):
        mt, top, ref, ms1, ms2 = weyl[t]
        print(f'  {t:2d} {len(sets[t]):5d}  {mt:.4f} ({top:4d})   {ref:.4f}'
              f'   {mt / ref:.3f}   {ms1:.3f}   {ms2:.3f}')

    rows = []
    for k in range(4, TMAX + 1):
        left = (f'{k} & {group(len(sets[k]))} & {group(u(k))} & '
                f'{psi[k]:.4f} & {len(sets[k]) ** -0.5:.4f} & '
                f'{psi_ref[k]:.4f} & {psi[k] / psi_ref[k]:.3f}')
        if k in weyl:
            mt, top, ref, ms1, ms2 = weyl[k]
            right = (f'{k} & {mt:.4f} ({top}) & {mt / ref:.3f} & '
                     f'{ms1:.3f} & {ms2:.3f}')
        else:
            right = '--- & --- & --- & --- & ---'
        rows.append(f'{left} & {right} \\\\')
    e.emit_table('tab_empirical', '\n'.join(rows) + '\n')

    for k in (1, 2, 3, 4, 7):
        e.emit(f'psi{k}', f'{psi[k]:.4f}', note=f'psi({k})')
    e.emit('psi14', f'{psi[TMAX]:.4f}', note='psi(14)')
    decay = (psi[TMAX] / psi[7]) ** (1.0 / (TMAX - 7))
    e.emit('psi_decay', f'{decay:.4f}', note='(psi(14)/psi(7))^(1/7)')
    ratios = [psi[k] / psi_ref[k] for k in range(7, TMAX + 1)]
    e.emit('psiref_lo', f'{min(ratios):.3f}', note='min psi/ref, k >= 7')
    e.emit('psiref_hi', f'{max(ratios):.3f}', note='max psi/ref, k >= 7')
    e.emit('inv_sqrt2', f'{2.0 ** -0.5:.4f}', note='2^(-1/2)')

    reson_ts = [t for t in range(6, TMAX + 1) if weyl[t][1] == weyl[6][1]]
    e.check('resonance_prefix',
            reson_ts == list(range(6, max(reson_ts) + 1)), str(reson_ts))
    reson_h = weyl[6][1]
    x = 2 * reson_h * adec
    frac = x - int(x)
    dist = min(frac, 1 - frac)
    e.check('resonance_breaks', all(u(t) * float(dist) > 1.0
                                    for t in range(max(reson_ts) + 1,
                                                   TMAX + 1)))
    e.emit('reson_h', reson_h, note='Resonant h for small t')
    e.emit('conv_q', 2 * reson_h, note='Convergent denominator of alpha')
    e.emit('conv_dist', f'{float(dist):.4e}', tex=sci_tex(float(dist), 4),
           note='||1054 alpha||')
    e.emit('reson_thi', max(reson_ts), note='Last t with argmax at 527')
    e.emit('Mt14', f'{weyl[TMAX][0]:.4f}', note='M_14')
    ms_vals = [weyl[t][4] for t in range(MS_TLO, TMAX + 1)]
    e.emit('ms_tlo', MS_TLO, note='input_param: start of MS_t range')
    e.emit('ms_lo', f'{min(ms_vals):.3f}', note='min MS_t(1024), t >= 11')
    e.emit('ms_hi', f'{max(ms_vals):.3f}', note='max MS_t(1024), t >= 11')
    e.emit('hmax', HMAX, note='input_param: largest h for Weyl sums')

    tail_sum = sum(psi[k] * (3.0 ** (k - TMAX)) * (2.0 + math.log(u(k)))
                   for k in range(4, TMAX + 1))
    e.check('tail_sum_exceeds_one', tail_sum > 1.0)
    e.emit('tail_sum', f'{tail_sum:.3f}', note='Prop. 5 harmonic tail, t=14')
    print(f'  Mean per-level decay (psi(14)/psi(7))^(1/7) = {decay:.4f}')
    print(f'  Convergent resonance ||{2 * reson_h} alpha|| = '
          f'{float(dist):.4e}; resonance through t = {max(reson_ts)}')
    print(f'  Proposition 5 harmonic tail sum at t={TMAX} = {tail_sum:.3f}')


def suite_lift_and_empirics(e, sets, ws, adec):
    print('\n=== Suite 5: Lift Identities, psi(k), M_t, MS_t, Riesz L_1 ===')
    lift_gap = 0.0
    for k in range(1, 5):
        for j in range(1, u(k)):
            if j % 3 != 0:
                big = char_sum_exact(sets[4], (3 ** (4 - k)) * j, u(4))
                small = (2 ** (4 - k)) * char_sum_exact(sets[k], j, u(k))
                lift_gap = max(lift_gap, abs(big - small))
    e.check('lift_scaling', lift_gap <= 1e-12 * len(sets[4]))
    rec_gap = max(lift_recursion_gap(sets, k)
                  for k in range(1, LIFT_KMAX + 1))
    e.check('lift_recursion', rec_gap <= 1e-12)
    print(f'  Lift identity S_4(3^(4-k) j) = 2^(4-k) S_k(j): max gap = '
          f'{lift_gap / len(sets[4]):.2e} of |R_4|')
    print(f'  Lift recursion (k = 1 to {LIFT_KMAX}, all 3 nmid j): max gap = '
          f'{rec_gap:.2e} of |R_k|')
    empirical_rows(sets, ws, adec, e)

    levels = riesz_levels(TMAX)
    steps = []
    for k in range(1, TMAX + 1):
        l1, l2 = levels[k]
        e.check(f'riesz_parseval_{k}', abs(l2 - 6 ** k) < 1e-6 * 6 ** k)
        if k >= RIESZ_MLO:
            steps.append(l1 / levels[k - 1][0])
    two_sqrt3 = 2.0 * math.sqrt(3.0)
    e.check('riesz_steps_flat', f'{min(steps):.4f}' == f'{max(steps):.4f}')
    e.check('riesz_steps_above', min(steps) > two_sqrt3)
    e.emit('riesz_ratio', f'{min(steps):.4f}', note='L_1 step ratio')
    e.emit('riesz_mlo', RIESZ_MLO, note='input_param: first m of L_1 steps')
    e.emit('two_sqrt3', f'{two_sqrt3:.4f}', note='2 sqrt(3)')
    print(f'  Riesz L1({TMAX}) = {levels[TMAX][0]:.6e}; step ratios '
          f'k = {RIESZ_MLO} to {TMAX} in [{min(steps):.4f}, '
          f'{max(steps):.4f}] vs 2*sqrt(3) = {two_sqrt3:.4f}')


def suite_exponents(e, adec):
    print(f'\n=== Suite 6: Decimal Exponents at {PREC}-Digit Working '
          'Precision ===')
    al = adec
    big_l = Decimal(1) / al
    save = al * (Decimal(1) - al)
    places = Decimal('0.0001')
    e.emit('prec', PREC, note='input_param: decimal digits')
    e.emit('alpha_d12', cut_dec(al, 12), note='alpha to 12 digits')
    e.emit('L_d12', cut_dec(big_l, 12), note='L = log_2 3 to 12 digits')
    e.emit('alpha_1m', cut_dec(save, 12), note='alpha(1 - alpha)')
    inv_ln3 = Decimal(1) / Decimal(3).ln()
    e.check('inv_ln3_below_cap', inv_ln3 < Decimal('0.92'))
    e.emit('inv_ln3', cut_dec(inv_ln3, 6), note='1/ln 3')
    print(f'  alpha            = {cut_dec(al, 20)}...')
    print(f'  L = log_2(3)     = {cut_dec(big_l, 20)}...')
    print(f'  alpha(1 - alpha) = {cut_dec(save, 20)}...')
    cases = (
        ('lag_half', Decimal('13.3'), Decimal('0.5')),
        ('lag_035', Decimal('13.3'), Decimal('0.35')),
        ('opt', Decimal('1'), Decimal('0.5')),
    )
    for tag, kap, c in cases:
        dstar = big_l * c / ((kap + 1) * (big_l + c))
        bstar = al - save * dstar
        d_safe = dstar.quantize(places, rounding=ROUND_FLOOR)
        b_at_d = al - save * d_safe
        b_safe = b_at_d.quantize(places, rounding=ROUND_CEILING)
        e.check(f'safe_round_{tag}', d_safe < dstar and b_at_d < b_safe)
        e.emit(f'dstar_{tag}', cut_dec(dstar, 12), note=f'delta* ({tag})')
        e.emit(f'bstar_{tag}', cut_dec(bstar, 12), note=f'beta* ({tag})')
        e.emit(f'dsafe_{tag}', str(d_safe), note=f'safe delta ({tag})')
        e.emit(f'bsafe_{tag}', str(b_safe), note=f'safe beta ({tag})')
        if tag != 'lag_035':
            gain = (al - bstar).quantize(Decimal('0.00001'),
                                         rounding=ROUND_HALF_EVEN)
            e.emit(f'saving_{tag}', str(gain), note=f'alpha - beta* ({tag})')
        print(f'  kappa={kap}, c={c}: delta*={cut_dec(dstar, 12)}..., '
              f'beta*={cut_dec(bstar, 12)}...')
        print(f'    safe delta={d_safe} -> beta(delta)='
              f'{cut_dec(b_at_d, 12)}... < {b_safe}')
    d_star, b_star, r3 = box1_snippet()
    print(f'  Box 1: d_star={d_star:.6f}, b_star={b_star:.6f}, R3={r3}')


def main():
    e = Emitter()
    adec = alpha_decimal(PREC)
    suite_witnesses(e)
    sets = suite_tail_sets(e)
    xs, ws = weyl_table(sets, adec)
    suite_bridge(e, sets, adec, ws)
    suite_majorant(e, sets, xs, ws)
    suite_lift_and_empirics(e, sets, ws, adec)
    suite_exponents(e, adec)
    plant_names = [c['name'] for c in e.checks
                   if c['name'].startswith('plant_') and c['ok']]
    suites = len([suite_witnesses, suite_tail_sets, suite_bridge,
                  suite_majorant, suite_lift_and_empirics, suite_exponents])
    e.emit('suites', suites, note='Verification suites run')
    e.emit('plants', len(plant_names), note='Planted faults caught')
    e.save()
    print(f'\nALL CHECKS PASSED: {suites} verification suites, '
          f'{len(plant_names)} planted faults caught, 0 failures')


if __name__ == '__main__':
    main()
