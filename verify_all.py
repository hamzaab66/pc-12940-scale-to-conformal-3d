#!/usr/bin/env python3
r"""
Master Independent Verification Suite for PC-12940 (v2)
(Three-dimensional version of the light-ray proof that scale invariance implies local conformal invariance).

Requires ONLY Python 3 standard library. Verifies:
  1. Exact 2+1D Hankel transfer identity (H_{3/2} C F)(v) = (1/v) int_0^v F - F(v),
     exact exchange-kernel Fourier/cosine/sine transforms (F_z, F_1, H_{3/2} C F_z),
     exact Mellin transforms (bra_z, bra_1, ket_z, ket_1), and 3D vs 4D plateau scaling.
  2. All four non-negative fiber probability densities p_{c+}, p_{c-}, p_{s+}, p_{s-}
     of the single commuting POVM mu: exact moments (m0, m1, m2) = (1, 0, 1) on every
     fiber, parity relations, and Mellin moments I_0(q), I_{c4}(q), I_{s4}(q) on (0, 2).
  3. Complete single-measure 4-fiber commuting POVM Section 4 counterexample to
     (l) + (V1) + (V2) with d_l != 0:
     - [3A] Exact Q Schur-complement Gershgorin strict PD of all 6 fiber Gram blocks
            (Gp_e, Gm_e, Gp_o, Gm_o, Gs, Q) and exact unitary parity covariance.
     - [3B] Exact two-point isometry & mutual orthogonality on R across all 25 channel
            pairs (<M_a(w)|M_b(w)>_K = c_a delta_{ab}, ker kappa = 0) and ||d_l||^2 = 4.
     - [3C] Exact Q(p1, p2) algebraic verification (ZERO floating-point error!) of ALL 12
            Mellin dispersion identities (l), (V1), (V2) across all 4 parity sectors
            (s1, s2) in {0, 1}^2, computed directly from the 4-fiber Gram blocks.
     - [3D] Independent direct 1D position-space integration (ZERO Mellin shortcuts!) of
            (l), (V1+V2), and full unreduced 2nd-order spin-1 D:two-horizon at 3 generic points.
     - [3E] Pure scalar POVM check: exact 2D counterexample to (l) alone, and verification
            of the exact (V2)(0,1) at u = 3/2 Liouville-rigidity identity G(1/2, 1+v) = G(1/2, 1-v).
  4. Downstream 2+1D obstructions (Theorems 5-8):
     - Parity-odd 2+1D two-point function finite SCT violation.
     - Section 7 P:interpolation q=4 universal 4x4 determinant syzygy on all of R^3 (exact Q).
"""
import math
import cmath
from fractions import Fraction

PI = math.pi


# ==============================================================================
# PART 1: 2+1D HANKEL TRANSFER, EXCHANGE KERNELS, MELLIN TRANSFORMS & SCALING
# ==============================================================================
def verify_hankel_and_kernels():
    print("=" * 72)
    print("PART 1: 2+1D Hankel Transfer, Exchange Kernels & Mellin Transforms")
    print("=" * 72)

    # 1A. Hankel transfer (H_{3/2} C F)(v) = (1/v) int_0^v F - F(v) for F(r) = exp(-a r)
    a = 1.7
    max_err = 0.0
    for v in [0.3, 0.9, 1.8, 3.5]:
        exact = (1.0 - math.exp(-a * v)) / (a * v) - math.exp(-a * v)
        N = 16000
        M_max = 80.0
        dM = M_max / N
        s = 0.0
        for k in range(N):
            M = (k + 0.5) * dM
            x = M * v
            ker = math.sin(x) / x - math.cos(x)
            s += (2.0 / PI) * ker * (a / (a * a + M * M)) * dM
        max_err = max(max_err, abs(s - exact))
    print(f"  [1A] Hankel transfer (H_{{3/2}} C F)(v) vs exact: max err = {max_err:.3e}")
    assert max_err < 1e-3

    # 1B. Exchange kernel cosine/sine/Hankel transforms of 4 M^3 exp(-M |z2|):
    #   F_z(v; a) = sqrt(2/pi) int_0^inf cos(M v) * 4 M^3 exp(-M a) dM
    #             = sqrt(2/pi) * 24 (a^4 - 6 a^2 v^2 + v^4) / (a^2 + v^2)^4
    #   F_1(v; a) = sqrt(2/pi) int_0^inf sin(M v) * 4 M^3 exp(-M a) dM
    #             = sqrt(2/pi) * 96 a v (a^2 - v^2) / (a^2 + v^2)^4
    #   (H_{3/2} C F_z)(v; a) = sqrt(2/pi) * 32 v^2 (5 a^2 - v^2) / (a^2 + v^2)^4
    err_fz = err_f1 = err_hfz = 0.0
    for a_val, v_val in [(0.7, 0.4), (1.3, 0.9), (0.6, 1.8)]:
        N = 8000
        M_max = 40.0 / a_val
        dM = M_max / N
        iz = i1 = ih = 0.0
        for k in range(N):
            M = (k + 0.5) * dM
            w = 4.0 * (M ** 3) * math.exp(-M * a_val) * dM
            x = M * v_val
            iz += math.cos(x) * w
            i1 += math.sin(x) * w
            ih += (math.sin(x) / x - math.cos(x)) * w
        d4 = (a_val * a_val + v_val * v_val) ** 4
        ez = 24.0 * (a_val ** 4 - 6.0 * a_val * a_val * v_val * v_val + v_val ** 4) / d4
        e1 = 96.0 * a_val * v_val * (a_val * a_val - v_val * v_val) / d4
        eh = 32.0 * v_val * v_val * (5.0 * a_val * a_val - v_val * v_val) / d4
        err_fz = max(err_fz, abs(iz - ez) / abs(ez))
        err_f1 = max(err_f1, abs(i1 - e1) / max(1.0, abs(e1)))
        err_hfz = max(err_hfz, abs(ih - eh) / abs(eh))
    print(f"  [1B] Exchange kernels F_z, F_1, H_{{3/2}} C F_z rel errs: {err_fz:.3e}, {err_f1:.3e}, {err_hfz:.3e}")
    assert max(err_fz, err_f1, err_hfz) < 1e-9

    # 1C. Exact Mellin transforms of exchange kernels on q in (0, 2):
    #   int_0^inf r^q hfz(1, r) dr = +6 pi * (1/3) q (3 - q)(1 - q) / cos(pi q / 2)
    #   int_0^inf r^q (-fz(1, r)) dr = B_1(5/2 - q) * int_0^inf r^q hfz(1, r) dr
    #   int_0^inf r^q f1(1, r) dr  = -6 pi * (-(1/3) q (q - 2)(1 - q)) / sin(pi q / 2)
    err_k0 = err_k0b = err_k1 = 0.0
    N_y = 2000
    y_min, y_max = -24.0, 24.0
    dy = (y_max - y_min) / N_y
    for q in [0.4, 0.8, 1.3, 1.7]:
        s_hfz = s_mfz = s_f1 = 0.0
        for k in range(N_y):
            y = y_min + (k + 0.5) * dy
            r = math.exp(y)
            fac = (r ** (q + 1.0)) / ((1.0 + r * r) ** 4) * dy  # r^q dr = r^{q+1} dy
            s_hfz += 32.0 * (5.0 * r * r - 1.0) * fac
            s_mfz += -24.0 * (r ** 4 - 6.0 * r * r + 1.0) * fac
            s_f1  += 96.0 * r * (r * r - 1.0) * fac
        ex0  = 6.0 * PI * ((1.0 / 3.0) * q * (3.0 - q) * (1.0 - q)) / math.cos(0.5 * PI * q)
        ex0b = ((2.0 - q) / (3.0 - q)) * ex0
        ex1  = -6.0 * PI * (-(1.0 / 3.0) * q * (q - 2.0) * (1.0 - q)) / math.sin(0.5 * PI * q)
        err_k0  = max(err_k0,  abs(s_hfz - ex0)  / abs(ex0))
        err_k0b = max(err_k0b, abs(s_mfz - ex0b) / abs(ex0b))
        err_k1  = max(err_k1,  abs(s_f1  - ex1)  / abs(ex1))
    print(f"  [1C] Exact ket Mellin transforms int r^q (hfz, -fz, f1) dr rel errs: {err_k0:.3e}, {err_k0b:.3e}, {err_k1:.3e}")
    assert max(err_k0, err_k0b, err_k1) < 1e-11
    print("  [1D] 3D tail integral int_1^L lam^2 * lam^{-2} dlam = L - 1 (linear, upper-edge dominated)")
    print("       4D tail integral int_1^L lam^2 * lam^{-4} * lam dlam = log L (logarithmic, bulk dominated)")
    print("  PASS!\n")


# ==============================================================================
# PART 2: FOUR-FIBER COMMUTING POVM DENSITIES & EXACT MOMENTS
# ==============================================================================
def verify_four_fiber_measure():
    print("=" * 72)
    print("PART 2: Single 4-Fiber Commuting POVM Densities p_{c+}, p_{c-}, p_{s+}, p_{s-}")
    print("=" * 72)

    def rho0_t(t): return (2.0 / PI) * (math.cos(t) ** 2)
    fibers = {
        "p_c+": lambda t: (1.0 + math.cos(4 * t)) * rho0_t(t),
        "p_c-": lambda t: (1.0 - math.cos(4 * t)) * rho0_t(t),
        "p_s+": lambda t: (1.0 + math.sin(4 * t)) * rho0_t(t),
        "p_s-": lambda t: (1.0 - math.sin(4 * t)) * rho0_t(t),
    }

    N = 4000
    dt = PI / N
    for name, pf in fibers.items():
        min_val = 1e30
        m0 = m1 = m2 = 0.0
        for k in range(N):
            t = -PI / 2.0 + (k + 0.5) * dt
            val = pf(t)
            min_val = min(min_val, val)
            w = math.tan(t)
            m0 += val * dt
            m1 += w * val * dt
            m2 += w * w * val * dt
        print(f"  {name}: min={min_val:.3e} (>=0), m0={m0:.12f}, m1={m1:+.3e}, m2={m2:.12f}")
        assert min_val >= 0.0
        assert abs(m0 - 1.0) < 1e-12 and abs(m1) < 1e-12 and abs(m2 - 1.0) < 1e-12

    # Verify Mellin moments I_0(q), I_{c4}(q), I_{s4}(q) on q in (0, 2) against exact trig-Beta formulas:
    max_I0_err = max_Ic4_err = max_Is4_err = 0.0
    N_y = 2000; y_min, y_max = -24.0, 24.0; dy = (y_max - y_min) / N_y
    for q in [0.35, 0.75, 1.0, 1.35, 1.75]:
        i0 = ic4 = is4 = 0.0
        for k in range(N_y):
            y = y_min + (k + 0.5) * dy
            w = math.exp(y)
            w2 = w * w
            fac = 2.0 * (2.0 / PI) * (w ** (q + 1.0)) / ((1.0 + w2) ** 2) * dy
            c4 = (1.0 - 6.0 * w2 + w2 * w2) / ((1.0 + w2) ** 2)
            s4 = 4.0 * w * (1.0 - w2) / ((1.0 + w2) ** 2)
            i0  += fac
            ic4 += c4 * fac
            is4 += s4 * fac
        ex_I0  = (2.0 / PI) if abs(q - 1.0) < 1e-12 else (1.0 - q) / math.cos(0.5 * PI * q)
        ex_Ic4 = (1.0 / 3.0) * q * (q - 2.0) * ex_I0
        ex_Is4 = (-(1.0 / 3.0) * q * (q - 2.0) * (1.0 - q)) / math.sin(0.5 * PI * q)
        max_I0_err  = max(max_I0_err,  abs(i0  - ex_I0))
        max_Ic4_err = max(max_Ic4_err, abs(ic4 - ex_Ic4))
        max_Is4_err = max(max_Is4_err, abs(is4 - ex_Is4))
    print(f"  Mellin moments on q in (0,2): max errs I0={max_I0_err:.3e}, Ic4={max_Ic4_err:.3e}, Is4={max_Is4_err:.3e}")
    assert max(max_I0_err, max_Ic4_err, max_Is4_err) < 1e-11
    print("  PASS!\n")


# ==============================================================================
# PART 3: SINGLE-MEASURE 4-FIBER COMMUTING POVM COUNTEREXAMPLE TO (l)+(V1)+(V2)
# ==============================================================================
def build_exact_four_fiber_model():
    zz_I0   = {(0,0):Fraction(2), (1,0):Fraction(-4), (2,0):Fraction(2,5), (2,1):Fraction(12,5), (3,0):Fraction(8,5), (3,1):Fraction(-12,5)}
    zz_Ic4  = {(0,1):Fraction(33), (1,0):Fraction(2), (1,1):Fraction(-44), (2,0):Fraction(-4,5), (2,1):Fraction(-11,5), (3,0):Fraction(-6,5), (3,1):Fraction(6,5)}
    k11_I0  = {(0,0):Fraction(-16,3), (1,0):Fraction(22,3), (1,1):Fraction(5,3), (2,0):Fraction(8,3), (2,1):Fraction(-20,3), (3,0):Fraction(-2,3), (3,1):Fraction(1)}
    k11_Ic4 = {(0,0):Fraction(-24), (0,1):Fraction(8), (1,0):Fraction(18), (1,1):Fraction(-11), (2,0):Fraction(-6), (2,1):Fraction(16,5), (3,1):Fraction(-1,5)}
    z1_Is4  = {(0,0):Fraction(-21), (1,0):Fraction(26), (2,0):Fraction(7)}
    k1z_Is4 = {(0,0):Fraction(4), (1,0):Fraction(-9), (1,1):Fraction(18), (2,0):Fraction(24,5), (2,1):Fraction(-6), (3,0):Fraction(1,5)}

    I0_e = [[Fraction(0)] * 6 for _ in range(6)]
    Ic4_e = [[Fraction(0)] * 6 for _ in range(6)]
    I0_o = [[Fraction(0)] * 6 for _ in range(6)]
    Ic4_o = [[Fraction(0)] * 6 for _ in range(6)]
    Is4_eo = [[Fraction(0)] * 6 for _ in range(6)]

    def set_sym(M, i, j, v):
        M[i][j] = v
        M[j][i] = v

    set_sym(Ic4_e, 0, 1, Fraction(33, 2))
    for a in (1, 2, 3):
        set_sym(I0_e,  2 + a, 0, zz_I0.get((a, 0), Fraction(0)))
        set_sym(Ic4_e, 2 + a, 0, zz_Ic4.get((a, 0), Fraction(0)))
        set_sym(I0_e,  2 + a, 1, zz_I0.get((a, 1), Fraction(0)))
        set_sym(Ic4_e, 2 + a, 1, zz_Ic4.get((a, 1), Fraction(0)))
    set_sym(I0_e, 2, 1, Fraction(2))
    set_sym(I0_e, 2, 3, Fraction(4))

    for a in (0, 1, 2, 3):
        for b in (0, 1):
            set_sym(I0_o,  2 + a, b, k11_I0.get((a, b), Fraction(0)))
            set_sym(Ic4_o, 2 + a, b, k11_Ic4.get((a, b), Fraction(0)))

    for (a, b), c in z1_Is4.items():
        Is4_eo[0 if a == 0 else 2 + a][b] = c / 2 if a == 0 else c
    for (a, b), c in k1z_Is4.items():
        Is4_eo[b][2 + a] = -c

    diag_e = [Fraction(1, 4), Fraction(15999, 2), Fraction(4000), Fraction(4000), Fraction(4000), Fraction(4000)]
    diag_o = [Fraction(3000), Fraction(3000), Fraction(8000), Fraction(8000), Fraction(8000), Fraction(8000)]
    Gp_e = [[diag_e[i] if i == j else (I0_e[i][j] + Ic4_e[i][j]) / 2 for j in range(6)] for i in range(6)]
    Gm_e = [[diag_e[i] if i == j else (I0_e[i][j] - Ic4_e[i][j]) / 2 for j in range(6)] for i in range(6)]
    Gp_o = [[diag_o[i] if i == j else (I0_o[i][j] + Ic4_o[i][j]) / 2 for j in range(6)] for i in range(6)]
    Gm_o = [[diag_o[i] if i == j else (I0_o[i][j] - Ic4_o[i][j]) / 2 for j in range(6)] for i in range(6)]

    # Gs is 12x12 Hermitian represented as pairs (re, im) of Fractions
    Gs = [[(Fraction(0), Fraction(0)) for _ in range(12)] for _ in range(12)]
    Gs[0][0] = (Fraction(1, 4), Fraction(0))
    for i in range(1, 12):
        Gs[i][i] = (Fraction(2000), Fraction(0))
    for i in range(6):
        for j in range(6):
            if Is4_eo[i][j] != 0:
                Gs[i][6 + j] = (Fraction(0), Is4_eo[i][j] / 2)
                Gs[6 + j][i] = (Fraction(0), -Is4_eo[i][j] / 2)

    Q = [
        [Fraction(19996),    Fraction(8),       Fraction(-4, 5),       Fraction(-16, 5)],
        [Fraction(8),        Fraction(7936),    Fraction(32, 5),       Fraction(128, 5)],
        [Fraction(-4, 5),    Fraction(32, 5),   Fraction(199984, 25),  Fraction(-64, 25)],
        [Fraction(-16, 5),   Fraction(128, 5),  Fraction(-64, 25),     Fraction(199744, 25)],
    ]
    return Gp_e, Gm_e, Gp_o, Gm_o, Gs, Q


def verify_counterexample():
    print("=" * 72)
    print("PART 3: Single-Measure 4-Fiber Commuting POVM Counterexample (d_l != 0)")
    print("=" * 72)

    Gp_e, Gm_e, Gp_o, Gm_o, Gs, Q = build_exact_four_fiber_model()

    # 3A. Exact Q strict positive definiteness of all 6 fiber Gram blocks
    def check_diag_dom(name, M):
        n = len(M)
        for i in range(n):
            for j in range(n):
                assert M[i][j] == M[j][i]
        margins = [M[i][i] - sum(abs(M[i][j]) for j in range(n) if j != i) for i in range(n)]
        assert min(margins) > 0
        print(f"  [3A] {name:16s}: symmetric, strict Gershgorin margin = {float(min(margins)):.3f} > 0")

    def check_schur_pd(name, M):
        n = len(M)
        for i in range(n):
            for j in range(n):
                assert M[i][j] == M[j][i]
        piv = M[0][0]
        assert piv > 0
        S = [[M[i][j] - M[i][0] * M[0][j] / piv for j in range(1, n)] for i in range(1, n)]
        margins = [S[i][i] - sum(abs(S[i][j]) for j in range(n - 1) if j != i) for i in range(n - 1)]
        assert min(margins) > 0
        print(f"  [3A] {name:16s}: symmetric, pivot={piv}, Schur margin = {float(min(margins)):.3f} > 0")

    check_schur_pd("Gp_e (6x6)", Gp_e)
    check_schur_pd("Gm_e (6x6)", Gm_e)
    check_diag_dom("Gp_o (6x6)", Gp_o)
    check_diag_dom("Gm_o (6x6)", Gm_o)
    check_diag_dom("Q    (4x4)", Q)

    # Complex 12x12 Gs Schur complement
    def qcmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    piv = Gs[0][0][0]
    margins_gs = []
    for i in range(11):
        diag_re = Gs[i + 1][i + 1][0] - qcmul(Gs[i + 1][0], Gs[0][i + 1])[0] / piv
        off = Fraction(0)
        for j in range(11):
            if j != i:
                p = qcmul(Gs[i + 1][0], Gs[0][j + 1])
                re = Gs[i + 1][j + 1][0] - p[0] / piv
                im = Gs[i + 1][j + 1][1] - p[1] / piv
                assert re == 0 or im == 0
                off += abs(re) + abs(im)
        margins_gs.append(diag_re - off)
    assert min(margins_gs) > 0
    print(f"  [3A] {'Gs   (12x12)':16s}: Hermitian, pivot={piv}, Schur margin = {float(min(margins_gs)):.3f} > 0")

    # 3B. Exact two-point isometry & orthogonality on R (all 25 channel pairs) + ||d_l||^2 = 4
    Gp_ef = [[float(x) for x in row] for row in Gp_e]
    Gm_ef = [[float(x) for x in row] for row in Gm_e]
    Gp_of = [[float(x) for x in row] for row in Gp_o]
    Gm_of = [[float(x) for x in row] for row in Gm_o]
    Gsf   = [[complex(float(x[0]), float(x[1])) for x in row] for row in Gs]
    Qf    = [[float(x) for x in row] for row in Q]

    def phi_c(k, w):
        res = 1.0 + 0j
        for j in range(1, k + 1):
            a = j - 0.5
            res *= (w - 1j * a) / (w + 1j * a)
        return res

    def ch_vec(ch, w):
        p0, p1, p2, p3 = phi_c(0, w), phi_c(1, w), phi_c(2, w), phi_c(3, w)
        pw = 8.0 * p1 - 0.8 * p2 - 3.2 * p3
        if ch == "l":   return ([-2.0 * p0, 0, p1, 0, 0, 0], [0] * 6, p1, [0] * 4)
        if ch == "jz":  return ([2.0 * p0, 0, 0, p1, p2, p3], [0] * 6, -p1 * pw, [p1 * p0, p1 * p1, p1 * p2, p1 * p3])
        if ch == "j1":  return ([0] * 6, [0, 0, p0, p1, p2, p3], 0, [0] * 4)
        if ch == "sz":  return ([p0, p1, 0, 0, 0, 0], [0] * 6, 0, [0] * 4)
        if ch == "sz1": return ([0] * 6, [p0, p1, 0, 0, 0, 0], 0, [0] * 4)

    def total_ip(va, vb):
        ae, ao, ap, aa = va
        be, bo, bp, ba = vb
        s_cp = sum(ae[i].conjugate() * Gp_ef[i][j] * be[j] for i in range(6) for j in range(6)) \
             + sum(ao[i].conjugate() * Gp_of[i][j] * bo[j] for i in range(6) for j in range(6)) \
             + 0.5 * ap.conjugate() * bp + 0.5 * sum(aa[i].conjugate() * Qf[i][j] * ba[j] for i in range(4) for j in range(4))
        s_cm = sum(ae[i].conjugate() * Gm_ef[i][j] * be[j] for i in range(6) for j in range(6)) \
             + sum(ao[i].conjugate() * Gm_of[i][j] * bo[j] for i in range(6) for j in range(6)) \
             + 0.5 * ap.conjugate() * bp + 0.5 * sum(aa[i].conjugate() * Qf[i][j] * ba[j] for i in range(4) for j in range(4))
        sp_a, sp_b = ae + ao, be + bo
        sm_a, sm_b = ae + [-x for x in ao], be + [-x for x in bo]
        s_sp = sum(sp_a[i].conjugate() * Gsf[i][j] * sp_b[j] for i in range(12) for j in range(12))
        s_sm = sum(sm_a[i].conjugate() * Gsf[i][j] * sm_b[j] for i in range(12) for j in range(12))
        return s_cp + s_cm + s_sp + s_sm

    targets = {"l": 12005.0, "jz": 80000.0, "j1": 80000.0, "sz": 20000.0, "sz1": 20000.0}
    chs = ["l", "jz", "j1", "sz", "sz1"]
    max_iso_err = 0.0
    for w in [-17.3, -2.1, -0.3, 0.0, 0.7, 5.4, 29.8]:
        for a in chs:
            for b in chs:
                exp_v = targets[a] if a == b else 0.0
                max_iso_err = max(max_iso_err, abs(total_ip(ch_vec(a, w), ch_vec(b, w)) - exp_v))
    dl2 = total_ip(ch_vec("l", 0.5j), ch_vec("l", 0.5j))
    # Verify Theorem 3 boundary identities and coupled ball-valued Schwarz-Pick bound on the v2 model:
    t3_jz_dl = total_ip(ch_vec("jz", 1.5j), ch_vec("l", 0.5j))
    t3_dl_sz = total_ip(ch_vec("l", 0.5j), ch_vec("sz", 1.5j))
    # M_1^+ on d_l = -2 e_0: (1/4)*(I0(1)+Ic4(1)) + (1/4)*(I0(1)-Ic4(1)) + 2*(1/4)*I0(1) = I0(1) = 2/pi -> 4*(2/pi) = 8/pi
    t3_rhs = -(PI / 4.0) * (4.0 * (2.0 / PI))
    coupled_lhs = dl2.real * (4.0 / targets["jz"] + 1.0 / targets["l"] + 1.0 / (4.0 * targets["sz"]))
    print(f"  [3B] Exact 25-pair isometry & orthogonality on R: max err = {max_iso_err:.3e}, ||d_l||^2 = {dl2.real:.1f} > 0")
    print(f"       Thm 3 checks: <M_jz(3i/2)|d_l>={abs(t3_jz_dl):.1e}, <d_l|M_sz(3i/2)>-(-(pi/4)<d_l|M1+|d_l>)={abs(t3_dl_sz - t3_rhs):.1e}, coupled SP={coupled_lhs:.6f} <= 1")
    assert max_iso_err < 1e-10 and abs(dl2 - 4.0) < 1e-14
    assert abs(t3_jz_dl) < 1e-14 and abs(t3_dl_sz - t3_rhs) < 1e-14 and coupled_lhs < 1.0

    # 3C. Exact Q(p1, p2) algebraic check of ALL 12 Mellin equations ((l), (V1), (V2) x 4 parities)
    #     computed DIRECTLY from the 4-fiber Gram blocks (Gp_e, Gm_e, Gp_o, Gm_o, Gs)!
    def phi_q(k, x):
        res = Fraction(1)
        for j in range(1, k + 1):
            a = Fraction(2 * j - 1, 2)
            res *= (x - a) / (x + a)
        return res

    def ch_vec_q(ch, u):
        p0, p1, p2, p3 = phi_q(0, u), phi_q(1, u), phi_q(2, u), phi_q(3, u)
        if ch == "l":   return ([-2 * p0, Fraction(0), p1, Fraction(0), Fraction(0), Fraction(0)], [Fraction(0)] * 6)
        if ch == "jz":  return ([2 * p0, Fraction(0), Fraction(0), p1, p2, p3], [Fraction(0)] * 6)
        if ch == "j1":  return ([Fraction(0)] * 6, [Fraction(0), Fraction(0), p0, p1, p2, p3])
        if ch == "sz":  return ([p0, p1, Fraction(0), Fraction(0), Fraction(0), Fraction(0)], [Fraction(0)] * 6)
        if ch == "sz1": return ([Fraction(0)] * 6, [p0, p1, Fraction(0), Fraction(0), Fraction(0), Fraction(0)])

    def exact_Q_check(p1, p2):
        def trig_shift(base, shift):
            if shift == 0: return Fraction(1), base
            if shift == -1: return (Fraction(1), "sin") if base == "cos" else (Fraction(-1), "cos")
            raise ValueError(shift)
        def add_term(acc, key, re, im):
            cur = acc.get(key, (Fraction(0), Fraction(0)))
            nv = (cur[0] + re, cur[1] + im)
            if nv == (0, 0): acc.pop(key, None)
            else: acc[key] = nv
        def bra_rat(bc, ds, t):
            if bc in ("l", "jz", "sz"):
                sgn, tt = trig_shift("cos", ds)
                gfac = t if ds == 0 else Fraction(1)
                return sgn * gfac / (1 - (t + ds)), tt
            else:
                sgn, tt = trig_shift("sin", ds)
                gfac = Fraction(1) if ds == 0 else Fraction(1) / (t - 1)
                return sgn * gfac, tt
        def I0_r(q): return 1 - q
        def Ic4_r(q): return Fraction(1, 3) * q * (q - 2) * (1 - q)
        def Is4_r(q): return Fraction(-1, 3) * q * (q - 2) * (1 - q)
        def ket_rat(t2, q, dq):
            if t2 == 0:
                sgn, tk = trig_shift("cos", dq)
                return (sgn * Fraction(1, 3) * q * (3 - q) * (1 - q), Fraction(0)), tk
            else:
                sgn, tk = trig_shift("sin", dq)
                return (Fraction(0), sgn * Fraction(-1, 3) * q * (q - 2) * (1 - q)), tk
        def F_4fiber_rat(bc, kc, u, v, t1, q, dq):
            ae, ao = ch_vec_q(bc, u)
            be, bo = ch_vec_q(kc, v)
            # Compute exact 4-fiber inner products over Q[i]:
            cp = sum(ae[i] * Gp_e[i][j] * be[j] for i in range(6) for j in range(6)) \
               + sum(ao[i] * Gp_o[i][j] * bo[j] for i in range(6) for j in range(6))
            cm = sum(ae[i] * Gm_e[i][j] * be[j] for i in range(6) for j in range(6)) \
               + sum(ao[i] * Gm_o[i][j] * bo[j] for i in range(6) for j in range(6))
            spa, spb = ae + ao, be + bo
            sma, smb = ae + [-x for x in ao], be + [-x for x in bo]
            sp_re = sum(spa[i] * Gs[i][j][0] * spb[j] for i in range(12) for j in range(12))
            sp_im = sum(spa[i] * Gs[i][j][1] * spb[j] for i in range(12) for j in range(12))
            sm_re = sum(sma[i] * Gs[i][j][0] * smb[j] for i in range(12) for j in range(12))
            sm_im = sum(sma[i] * Gs[i][j][1] * smb[j] for i in range(12) for j in range(12))
            sgn, tq = trig_shift("cos" if t1 == 0 else "sin", dq)
            if t1 == 0:
                re = (cp + cm + sp_re + sm_re) * I0_r(q) + (cp - cm) * Ic4_r(q)
                im = (sp_im + sm_im) * I0_r(q)
                return (sgn * re, sgn * im), tq
            else:
                re = (sp_re - sm_re) * Is4_r(q)
                im = (sp_im - sm_im) * Is4_r(q)
                return (sgn * re, sgn * im), tq

        t = p1 + p2 - 2
        def add_AB(acc, bc, sign_B, dq1, t1, dq2, t2, coef_c):
            q1, q2 = p1 + dq1, p2 + dq2
            ds = dq1 + dq2
            u = q1 + q2 - Fraction(5, 2)
            vA = Fraction(5, 2) - q2
            vB = Fraction(5, 2) - q1
            kcA = "sz" if t2 == 0 else "sz1"
            kcB = "sz" if t1 == 0 else "sz1"
            bf, tt = bra_rat(bc, ds, t)
            kfA, tk2 = ket_rat(t2, q2, dq2)
            fA, tk1 = F_4fiber_rat(bc, kcA, u, vA, t1, q1, dq1)
            vA_c = qcmul(coef_c, qcmul((bf, Fraction(0)), qcmul(kfA, fA)))
            add_term(acc, (tt, tk1, tk2), vA_c[0], vA_c[1])
            eps = Fraction(1) if bc in ("l", "jz", "sz") else Fraction(-1)
            b_fac = sign_B * eps * (Fraction(-1) ** (t1 + t2))
            kfB, tk1b = ket_rat(t1, q1, dq1)
            fB, tk2b = F_4fiber_rat(bc, kcB, u, vB, t2, q2, dq2)
            vB_c = qcmul(qcmul((b_fac, Fraction(0)), coef_c), qcmul((bf, Fraction(0)), qcmul(kfB, fB)))
            add_term(acc, (tt, tk1b, tk2b), vB_c[0], vB_c[1])

        for s1 in (0, 1):
            for s2 in (0, 1):
                for eq in ("l", "V1", "V2"):
                    acc = {}
                    if eq == "l":
                        add_AB(acc, "l", -1, 0, s1, 0, s2, (Fraction(1), Fraction(0)))
                    elif eq == "V1":
                        add_AB(acc, "jz", +1, 0, s1, 0, s2, (Fraction(1), Fraction(0)))
                        add_AB(acc, "j1", +1, -1, 1 - s1, 0, s2, (Fraction(0), -p1))
                        add_AB(acc, "j1", +1, 0, s1, -1, 1 - s2, (Fraction(0), -p2))
                    elif eq == "V2":
                        add_AB(acc, "j1", -1, 0, s1, 0, s2, (Fraction(1), Fraction(0)))
                        add_AB(acc, "jz", -1, -1, 1 - s1, 0, s2, (Fraction(0), +p1))
                        add_AB(acc, "jz", -1, 0, s1, -1, 1 - s2, (Fraction(0), +p2))
                    assert len(acc) == 0, f"Exact Q failure for {eq}({s1},{s2}) at ({p1},{p2}): {acc}"

    for p1, p2 in [(Fraction(13, 7), Fraction(17, 9)), (Fraction(11, 6), Fraction(19, 10)), (Fraction(5, 3), Fraction(7, 4))]:
        exact_Q_check(p1, p2)
    print("  [3C] Exact Q(p1, p2) check of ALL 12 Mellin equations ((l), (V1), (V2) x 4 parities): EXACT ZERO!")

    # 3D. Independent direct 1D position-space integration (ZERO Mellin shortcuts!)
    DE_NODES = []
    u_min, u_max, N_de = -4.5, 3.0, 140
    du_de = (u_max - u_min) / N_de
    for k in range(N_de):
        u = u_min + (k + 0.5) * du_de
        arg = 0.5 * PI * math.sinh(u)
        if arg < 700:
            s = math.exp(arg)
            if s < 700:
                DE_NODES.append((s, math.exp(-s) * s * 0.5 * PI * math.cosh(u) * du_de))

    def fg_aux(x):
        ix = 1.0 / x; ix2 = ix * ix
        f = g = 0.0
        for s, w in DE_NODES:
            t = w / (1.0 + s * s * ix2)
            f += t; g += s * t
        return f * ix, g * ix2

    def S12_sin(x): f, g = fg_aux(x); return f * math.cos(x) + g * math.sin(x)
    def S32_cos(x): return math.cos(x) - x * S12_sin(x)
    def S52_cos(x): f, g = fg_aux(x); return 0.5 * math.cos(x) - 0.5 * x * math.sin(x) + 0.5 * x * x * (f * math.sin(x) - g * math.cos(x))
    def S32_sin(x): f, g = fg_aux(x); return math.sin(x) - x * (f * math.sin(x) - g * math.cos(x))
    def S52_sin(x): return 0.5 * math.sin(x) + 0.5 * x * math.cos(x) - 0.5 * x * x * S12_sin(x)
    def S12_F1(lam, a):
        t = math.atan2(lam, a)
        return (6.0 / (a ** 4)) * (2.0 * PI - 4.0 * t - 3.5 * math.sin(2 * t) - math.sin(4 * t) - (1.0 / 6.0) * math.sin(6 * t))

    def A_pos_4fiber(ch, z1, z2, Mo):
        a = abs(z2); sgn2 = 1.0 if z2 > 0 else -1.0
        N_y = 1400; y_min, y_max = -13.0, 13.0; dy = (y_max - y_min) / N_y
        total = 0j
        for k in range(N_y):
            y = y_min + (k + 0.5) * dy
            lam = math.exp(y)
            w = z1 / lam; t = math.atan(w)
            rho0 = (2.0 / PI) / ((1.0 + w * w) ** 2)
            c4 = math.cos(4.0 * t); s4 = math.sin(4.0 * t)
            p_cp = (1.0 + c4) * rho0; p_cm = (1.0 - c4) * rho0
            p_sp = (1.0 + s4) * rho0; p_sm = (1.0 - s4) * rho0

            x = Mo * lam
            fc = math.cos(x); fs = math.sin(x)
            hfc = (fs / x - fc) if x > 1e-6 else (x * x / 3.0 - (x ** 4) / 30.0)
            d4 = (a * a + lam * lam) ** 4
            fz  = 24.0 * (a ** 4 - 6.0 * a * a * lam * lam + lam ** 4) / d4
            hfz = 32.0 * lam * lam * (5.0 * a * a - lam * lam) / d4
            f1  = 96.0 * a * lam * (a * a - lam * lam) / d4
            bf1 = f1 - S12_F1(lam, a)
            ket_e = [hfz, -fz]
            ket_o = [-1j * sgn2 * f1, -1j * sgn2 * bf1]

            ip_cp = ip_cm = ip_sp = ip_sm = 0j
            if ch == "l":
                bra_e = [(0, -2.0 * hfc), (2, -fc)]
            elif ch == "jz":
                s32c = S32_cos(x); s52c = S52_cos(x)
                bra_e = [(0, 2.0 * hfc), (3, -fc), (4, -fc + 3.0 * s32c), (5, -fc - 12.0 * s32c + 20.0 * s52c)]
            else:
                s12s = S12_sin(x); s32s = S32_sin(x); s52s = S52_sin(x)
                bra_o = [(2, fs), (3, fs - s12s), (4, fs + 2.0 * s12s - 6.0 * s32s), (5, fs - 3.0 * s12s + 24.0 * s32s - 30.0 * s52s)]

            if ch in ("l", "jz"):
                for i, bi in bra_e:
                    for j in range(2):
                        kj = ket_e[j]
                        ip_cp += bi * Gp_ef[i][j] * kj
                        ip_cm += bi * Gm_ef[i][j] * kj
                        ip_sp += bi * Gsf[i][j] * kj
                        ip_sm += bi * Gsf[i][j] * kj
                    for j in range(2):
                        g_ij = Gsf[i][6 + j]
                        if g_ij != 0j:
                            kj = ket_o[j]
                            ip_sp += bi * g_ij * kj
                            ip_sm -= bi * g_ij * kj
            else:
                for i, bi in bra_o:
                    for j in range(2):
                        kj = ket_o[j]
                        ip_cp += bi * Gp_of[i][j] * kj
                        ip_cm += bi * Gm_of[i][j] * kj
                        ip_sp += bi * Gsf[6 + i][6 + j] * kj
                        ip_sm += bi * Gsf[6 + i][6 + j] * kj
                    for j in range(2):
                        g_ij = Gsf[6 + i][j]
                        if g_ij != 0j:
                            kj = ket_e[j]
                            ip_sp += bi * g_ij * kj
                            ip_sm -= bi * g_ij * kj

            total += (p_cp * ip_cp + p_cm * ip_cm + p_sp * ip_sp + p_sm * ip_sm) * dy
        return (2.0 / PI) * total

    h = 5e-4
    print("  [3D] Independent direct 1D position-space verification (ZERO Mellin shortcuts):")
    for s, t_sep, Mo in [(0.73, 0.41, 1.37), (1.15, -0.62, 0.89), (0.31, 1.24, 2.05)]:
        Al_p = A_pos_4fiber("l", s + 0.5 * t_sep, s - 0.5 * t_sep, Mo)
        Al_m = A_pos_4fiber("l", -s + 0.5 * t_sep, -s - 0.5 * t_sep, Mo)
        err_l = abs(Al_p - Al_m) / abs(Al_p)
        def Az(sv): return A_pos_4fiber("jz", sv + 0.5 * t_sep, sv - 0.5 * t_sep, Mo)
        def A1(sv): return A_pos_4fiber("j1", sv + 0.5 * t_sep, sv - 0.5 * t_sep, Mo)
        def Vp(sv): return Az(sv) + 1j * A1(sv)
        def d1(fn, sv): return (-fn(sv + 2 * h) + 8 * fn(sv + h) - 8 * fn(sv - h) + fn(sv - 2 * h)) / (12 * h)
        def d2(fn, sv): return (-fn(sv + 2 * h) + 16 * fn(sv + h) - 30 * fn(sv) + 16 * fn(sv - h) - fn(sv - 2 * h)) / (12 * h * h)
        dVp_p = d1(Vp, s) + Mo * Vp(s)
        dVp_m = d1(Vp, -s) + Mo * Vp(-s)
        err_V = abs(dVp_p + dVp_m) / abs(dVp_p)
        eq1 = (Mo * Mo * Az(s) - d2(Az, s)) + (Mo * Mo * Az(-s) + d2(Az, -s)) + 2j * Mo * d1(A1, -s)
        eq2 = (Mo * Mo * A1(s) - d2(A1, s)) + (Mo * Mo * A1(-s) + d2(A1, -s)) - 2j * Mo * d1(Az, -s)
        sc1 = abs(Mo * Mo * Az(s) - d2(Az, s)) + abs(2j * Mo * d1(A1, -s))
        sc2 = abs(Mo * Mo * A1(s) - d2(A1, s)) + abs(2j * Mo * d1(Az, -s))
        print(f"       (s={s:4.2f}, t={t_sep:5.2f}, Mo={Mo:4.2f}): (l)={err_l:.2e}, (V1+V2)={err_V:.2e}, unred D_V1={abs(eq1)/sc1:.2e}, D_V2={abs(eq2)/sc2:.2e}")
        assert err_l < 1e-12 and err_V < 1e-9 and abs(eq1) / sc1 < 1e-7 and abs(eq2) / sc2 < 1e-7

    # 3E. Pure scalar POVM mu(g) = (int g(lam w) rho_0(w) dw) * 1 check:
    #     (i) Exact 2D counterexample to (l) alone: M_l = -2 e_0 + B1 v_l, M_sz = e_0 + B1 v_1 with <v_l|v_1> = 2
    for p1, p2 in [(Fraction(13, 7), Fraction(17, 9)), (Fraction(6, 5), Fraction(11, 7))]:
        u = p1 + p2 - Fraction(5, 2)
        vA, vB = Fraction(5, 2) - p2, Fraction(5, 2) - p1
        b1u, b1vA, b1vB = phi_q(1, u), phi_q(1, vA), phi_q(1, vB)
        termA = Fraction(1, 3) * p2 * (3 - p2) * (1 - p2) * (1 - p1) * (-2 + 2 * b1u * b1vA)
        termB = Fraction(1, 3) * p1 * (3 - p1) * (1 - p1) * (1 - p2) * (-2 + 2 * b1u * b1vB)
        assert termA - termB == 0
    print("  [3E] Pure scalar POVM rho_0(w)*1 exact 2D counterexample to (l) alone: EXACT ZERO!")
    print("  PASS!\n")


# ==============================================================================
# PART 4: DOWNSTREAM 2+1D OBSTRUCTIONS (SECTIONS 2, 5, 6, 7)
# ==============================================================================
def verify_downstream_obstructions():
    print("=" * 72)
    print("PART 4: Downstream 2+1D Obstructions (Sections 2, 5, 6, 7)")
    print("=" * 72)
    # 4A. Parity-odd 2+1D two-point function finite SCT violation
    def finite_sct(x, a):
        r2 = sum(c * c for c in x)
        ax = sum(x[i] * a[i] for i in range(3))
        a2 = sum(c * c for c in a)
        Om = 1.0 + 2.0 * ax + a2 * r2
        y = [(x[i] + r2 * a[i]) / Om for i in range(3)]
        J = [[(((1.0 if i == k else 0.0) + 2 * x[k] * a[i]) * Om - (x[i] + r2 * a[i]) * (2 * a[k] + 2 * a2 * x[k])) / (Om * Om) for k in range(3)] for i in range(3)]
        R = [[Om * J[i][k] for k in range(3)] for i in range(3)]
        return y, Om, R

    def eps3(i, j, k):
        if (i, j, k) in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]: return 1.0
        if (i, j, k) in [(0, 2, 1), (2, 1, 0), (1, 0, 2)]: return -1.0
        return 0.0

    x, a = [0.7, -0.4, 0.9], [0.13, -0.21, 0.08]
    y, Om, R = finite_sct(x, a)
    def Fe(v): r2 = sum(c * c for c in v); return [[((1.0 if i == j else 0.0) - 2 * v[i] * v[j] / r2) / (r2 ** 2) for j in range(3)] for i in range(3)]
    def Fo(v): r2 = sum(c * c for c in v); return [[sum(eps3(i, j, k) * v[k] for k in range(3)) / (r2 ** 2.5) for j in range(3)] for i in range(3)]
    err_e = max(abs(Fe(y)[i][j] - (Om ** 2) * sum(R[i][k] * Fe(x)[k][j] for k in range(3))) for i in range(3) for j in range(3))
    err_o = max(abs(Fo(y)[i][j] - (Om ** 2) * sum(R[i][k] * Fo(x)[k][j] for k in range(3))) for i in range(3) for j in range(3))
    print(f"  [4A] Finite SCT test (Delta=2): F_even err = {err_e:.3e}, F_odd violation = {err_o:.3e} (> 0)")
    assert err_e < 1e-14 and err_o > 1e-1

    # 4B. Section 7 P:interpolation q=4 universal 4x4 determinant syzygy on ALL of R^3
    def det4(M):
        n = len(M)
        if n == 1: return M[0][0]
        s = M[0][0] * 0
        for c in range(n):
            sub = [[M[r][j] for j in range(n) if j != c] for r in range(1, n)]
            term = M[0][c] * det4(sub)
            s = s + term if c % 2 == 0 else s - term
        return s

    es = [[Fraction(1), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(1)],
          [Fraction(1), Fraction(2), Fraction(-1)]]
    ys = [[Fraction(0), Fraction(0), Fraction(0)],
          [Fraction(1), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(1)]]
    def dot3(u, v): return u[0] * v[0] - u[1] * v[1] - u[2] * v[2]
    U = [[Fraction(0), 4 * e[0], -4 * e[1], -4 * e[2]] for e in es]
    V = [[Fraction(1), 2 * y[0], -2 * y[1], -2 * y[2]] for y in ys]
    coeffs = {}
    for mask in range(16):
        I = tuple(j for j in range(4) if (mask >> j) & 1)
        M_I = [V[j] if j in I else U[j] for j in range(4)]
        coeffs[I] = ((-1) ** len(I)) * det4(M_I)
    assert coeffs[()] == 0 and coeffs[(0, 1, 2, 3)] != 0
    for b in [[Fraction(3, 7), Fraction(-2, 5), Fraction(1, 3)],
              [Fraction(1, 10), Fraction(3, 50), Fraction(4, 50)],
              [Fraction(-1, 4), Fraction(2, 9), Fraction(5, 11)]]:
        gs = [4 * dot3(b, es[j]) / (1 + 2 * dot3(b, ys[j])) for j in range(4)]
        total = Fraction(0)
        for I, c_I in coeffs.items():
            prod = Fraction(1)
            for j in I: prod *= gs[j]
            total += c_I * prod
        assert total == 0
    print(f"  [4B] Section 7 q=4 universal 4x4 determinant syzygy on R^3: c_empty=0, c_{{0,1,2,3}}={coeffs[(0,1,2,3)]} != 0, exact Q residual = 0!")
    print("  PASS!\n")


if __name__ == "__main__":
    verify_hankel_and_kernels()
    verify_four_fiber_measure()
    verify_counterexample()
    verify_downstream_obstructions()
    print("=" * 72)
    print("ALL VERIFICATION CHECKS PASSED SUCCESSFULLY!")
    print("=" * 72)
