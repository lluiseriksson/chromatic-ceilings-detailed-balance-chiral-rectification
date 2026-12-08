"""Zero-float exact SymPy verification suite for:
Chromatic Commutation Ceilings, Exact 2N - 2 Detailed-Balance Saturation,
and Strict Basis Separation in Driven Quantum Markov Semigroups.

Strict zero-float / zero-true-division policy (AST-audited in pytest):
No float literals, no float() calls, no '/' true-division operators on numbers
or matrices (only sp.Rational, sp.Integer, sp.sqrt, sp.I, and exact ring ops).
"""

from __future__ import annotations

import sympy as sp


def dedekind_psi(n: int) -> int:
    """Compute Dedekind psi(n) = n * prod_{p | n} (1 + 1/p) in pure integer arithmetic."""
    factors = sp.factorint(n)
    res = n
    for p in factors:
        res = (res // p) * (p + 1)
    return int(res)


def gell_mann_basis_sympy(n: int) -> list[sp.Matrix]:
    """Orthonormal Hermitian Gell-Mann basis of sl_n(C) with W_0 first:
    - X_{j, n-1} for j = 0..n-2
    - Y_{j, n-1} for j = 0..n-2
    - H_{n-1} = diag(1, ..., 1, -(n-1)) / sqrt(n(n-1))
    - X_{j, k}, Y_{j, k} for 0 <= j < k <= n-2
    - H_m = diag(1,...,1,-m,0,...,0) / sqrt(m(m+1)) for m = 1..n-2.
    """
    inv_rt2 = sp.Rational(1, 1) * sp.sqrt(sp.Rational(1, 2))
    basis: list[sp.Matrix] = []
    # X_{j, n-1}
    for j in range(n - 1):
        m = sp.zeros(n, n)
        m[j, n - 1] = inv_rt2
        m[n - 1, j] = inv_rt2
        basis.append(m)
    # Y_{j, n-1}
    for j in range(n - 1):
        m = sp.zeros(n, n)
        m[j, n - 1] = -sp.I * inv_rt2
        m[n - 1, j] = sp.I * inv_rt2
        basis.append(m)
    # H_{n-1}
    d0 = sp.zeros(n, n)
    inv_d0 = sp.sqrt(sp.Rational(1, n * (n - 1)))
    for j in range(n - 1):
        d0[j, j] = inv_d0
    d0[n - 1, n - 1] = -sp.Integer(n - 1) * inv_d0
    basis.append(d0)
    # Internal su(n-1) off-diagonals
    for j in range(n - 1):
        for k in range(j + 1, n - 1):
            mx = sp.zeros(n, n)
            mx[j, k] = inv_rt2
            mx[k, j] = inv_rt2
            basis.append(mx)
            my = sp.zeros(n, n)
            my[j, k] = -sp.I * inv_rt2
            my[k, j] = sp.I * inv_rt2
            basis.append(my)
    # Remaining Cartan generators H_1 .. H_{n-2}
    for m_idx in range(1, n - 1):
        dm = sp.zeros(n, n)
        inv_dm = sp.sqrt(sp.Rational(1, m_idx * (m_idx + 1)))
        for j in range(m_idx):
            dm[j, j] = inv_dm
        dm[m_idx, m_idx] = -sp.Integer(m_idx) * inv_dm
        basis.append(dm)
    return basis


def verify_orthonormal_hermitian(basis: list[sp.Matrix], n: int) -> None:
    """Verify Hermiticity, tracelessness, and Hilbert-Schmidt orthonormality."""
    d = n * n - 1
    assert len(basis) == d
    for a in range(d):
        assert sp.expand(basis[a] - basis[a].H) == sp.zeros(n, n)
        assert sp.expand(sp.trace(basis[a])) == 0
        for b in range(d):
            ip = sp.expand(sp.trace(basis[a].H * basis[b]))
            expected = sp.Integer(1) if a == b else sp.Integer(0)
            assert ip == expected


def verify_chromatic_pinching_identities() -> dict[str, bool]:
    """Check 1: Symbolic verification of the real-algebraic Chromatic Pinching
    identities for c = 2, 3, 4 on generic c-colored symmetric matrices."""
    results: dict[str, bool] = {}
    for c in (2, 3, 4):
        # Test on n = 2*c with 2 vertices per color class
        n = 2 * c
        col = [i // 2 for i in range(n)]
        v = [sp.Symbol(f"v{i}", real=True) for i in range(n)]
        M = sp.zeros(n, n)
        for i in range(n):
            for j in range(i + 1, n):
                if col[i] != col[j]:
                    s = sp.Symbol(f"m_{i}_{j}", real=True)
                    M[i, j] = s
                    M[j, i] = s
        v_vec = sp.Matrix(v)
        norm_v = (v_vec.T * v_vec)[0]
        quad_v = (v_vec.T * M * v_vec)[0]
        sum_norm = sp.Integer(0)
        sum_quad = sp.Integer(0)
        for r in range(c):
            w_r = sp.Matrix([v[i] - sp.Integer(c) * (v[i] if col[i] == r else sp.Integer(0)) for i in range(n)])
            sum_norm += (w_r.T * w_r)[0]
            sum_quad += (w_r.T * M * w_r)[0]
        assert sp.expand(sum_norm - sp.Integer(c * (c - 1)) * norm_v) == 0
        assert sp.expand(sum_quad + sp.Integer(c) * quad_v) == 0
        results[f"c={c}"] = True
    return results


def verify_dedekind_wh_colorings() -> dict[int, int]:
    """Check 2: Exact Dedekind psi(N) maximal cyclic subgroup cover of Z_N^2 \\ {0}
    for N = 2..9, verifying full coverage, exact count psi(N), and intra-subgroup commutation."""
    counts: dict[int, int] = {}
    for n in range(2, 10):
        # Enumerate all cyclic subgroups of order n in Z_n^2:
        # generators (u1, u2) with gcd(u1, u2, n) == 1, up to unit scaling mod n.
        seen_subgroups: set[frozenset[tuple[int, int]]] = set()
        for u1 in range(n):
            for u2 in range(n):
                if sp.igcd(u1, u2, n) == 1:
                    sg = frozenset(((k * u1) % n, (k * u2) % n) for k in range(1, n))
                    seen_subgroups.add(sg)
        psi_n = dedekind_psi(n)
        assert len(seen_subgroups) == psi_n, f"N={n}: got {len(seen_subgroups)}, expected {psi_n}"
        # Check complete cover of Z_n^2 \ {(0,0)}
        covered: set[tuple[int, int]] = set()
        for sg in seen_subgroups:
            covered.update(sg)
            # Check pairwise symplectic commutation inside every subgroup
            pts = list(sg)
            for a1, a2 in pts:
                for b1, b2 in pts:
                    assert (a1 * b2 - a2 * b1) % n == 0
        all_nz = {(x, y) for x in range(n) for y in range(n) if (x, y) != (0, 0)}
        assert covered == all_nz
        counts[n] = psi_n
    return counts


def verify_gell_mann_colorings() -> dict[int, int]:
    """Check 3: Exact cyclic 1-factorization coloring of G_GM(N) for N = 2..8,
    giving <= 2N - 1 colors for even N and <= 2N + 1 colors for odd N (exact 7 for N = 3)."""
    color_counts: dict[int, int] = {}
    for n in range(2, 9):
        # Vertices of G_GM(N): ("X", j, k), ("Y", j, k) for 0<=j<k<n, and ("H", m) for 1<=m<n.
        # Edge colors of K_n:
        if n % 2 == 0:
            m_mod = n - 1
            num_edge_colors = n - 1
            def ec(j: int, k: int) -> int:
                if k == n - 1:
                    return (2 * j) % m_mod
                return (j + k) % m_mod
        else:
            m_mod = n
            num_edge_colors = n
            def ec(j: int, k: int) -> int:
                return (j + k) % m_mod

        color_map: dict[tuple[str, int, int], int] = {}
        for j in range(n):
            for k in range(j + 1, n):
                c = ec(j, k)
                color_map[("X", j, k)] = c
                color_map[("Y", j, k)] = num_edge_colors + c
        cartan_color = 2 * num_edge_colors
        for m_idx in range(1, n):
            color_map[("H", m_idx, 0)] = cartan_color

        # Check validity: monochromatic pairs commute!
        verts = list(color_map.keys())
        for idx1 in range(len(verts)):
            v1 = verts[idx1]
            for idx2 in range(idx1 + 1, len(verts)):
                v2 = verts[idx2]
                if color_map[v1] == color_map[v2]:
                    # Same color must be either both H (all Cartan commute) or both X / both Y with disjoint edges!
                    if v1[0] == "H":
                        assert v2[0] == "H"
                    else:
                        assert v1[0] == v2[0]
                        assert len({v1[1], v1[2], v2[1], v2[2]}) == 4
        total_colors = cartan_color + 1
        expected = (2 * n - 1) if (n % 2 == 0) else (2 * n + 1)
        assert total_colors == expected
        color_counts[n] = total_colors
    return color_counts


def verify_exact_rational_N_minus_2_book_proof() -> dict[int, int]:
    """Check 4: Non-asymptotic Book proof of unbounded GNS-detailed-balance rectification
    M_coh = (J_{N-1} - I_{N-1}) (+) 0_{N^2 - N} for N = 4, 5, 6 with rational rates gamma(X_{j,N-1}) = (j+1)^2."""
    ratios: dict[int, int] = {}
    for n in (4, 5, 6):
        basis = gell_mann_basis_sympy(n)
        verify_orthonormal_hermitian(basis, n)
        d = n * n - 1
        m = n - 1
        # Rates: gamma(X_{j, n-1}) = (j+1)^2 for j=0..m-1, all remaining rates = 1
        gamma = [sp.Integer((j + 1) ** 2) for j in range(m)] + [sp.Integer(1)] * (d - m)
        sqg = [sp.Integer(j + 1) for j in range(m)] + [sp.Integer(1)] * (d - m)
        # Skew-symmetric A on top-left (m x m): A_{k,j} = 2*(j+1)*(k+1) / ((j+1)^2 - (k+1)^2)
        # iH = A (+) 0_1 => H = -i * (A (+) 0_1) is Hermitian (purely imaginary skew-symmetric)!
        H = sp.zeros(n, n)
        for j in range(m):
            for k in range(m):
                if j != k:
                    # Wait: S_{j,k} = (gamma_j - gamma_k)/(2 sqrt(gamma_j gamma_k))
                    # [iH, X_{j, n-1}] = sum_k (iH)_{k,j} X_{k, n-1} => T_{k,j} = (iH)_{k,j}
                    # Want S_{k,j} * T_{k,j} = 1 => (iH)_{k,j} = 1 / S_{k,j} = 2*(j+1)*(k+1) / ((k+1)^2 - (j+1)^2)
                    a_kj = sp.Rational(2 * (j + 1) * (k + 1), (k + 1) ** 2 - (j + 1) ** 2)
                    H[k, j] = -sp.I * a_kj
        assert sp.simplify(H - H.H) == sp.zeros(n, n)
        # Build M_coh
        M = sp.zeros(d, d)
        for b in range(d):
            comm = sp.I * (H * basis[b] - basis[b] * H)
            for a in range(d):
                if gamma[a] == gamma[b]:
                    M[a, b] = sp.Integer(0)
                else:
                    t_ab = sp.simplify(sp.trace(basis[a].H * comm))
                    s_ab = (gamma[a] - gamma[b]) * sp.Rational(1, 2) * sp.Rational(1, int(sqg[a] * sqg[b]))
                    M[a, b] = sp.simplify(s_ab * t_ab)
        # Check exact equality with (J_m - I_m) (+) 0_{d - m}!
        target = sp.zeros(d, d)
        for a in range(m):
            for b in range(m):
                if a != b:
                    target[a, b] = sp.Integer(1)
        assert M == target
        ratios[n] = m - 1  # = N - 2
    return ratios


def verify_exact_2N_minus_2_W0_limit() -> dict[int, int]:
    """Check 5: Exact symbolic (eps, Gamma) verification of the 2N - 2 saturation family
    on W_0 = span{X_{j,N-1}, Y_{j,N-1}, H_{N-1}} for N = 2, 3, 4, 5.
    Verifies exact zero external block, exact (J_{m}-I_{m}) on XX and YY blocks for ALL eps > 0,
    and exact symbolic limit M_coh -> (J_{2N-1} - I_{2N-1}) (+) 0 as eps -> 0+, Gamma -> oo."""
    limits: dict[int, int] = {}
    eps = sp.Symbol("eps", positive=True)
    rtG = sp.Symbol("rtG", positive=True)  # rtG = sqrt(Gamma)
    Gamma = rtG ** 2
    Lam = sp.Integer(4)
    rtLam = sp.Integer(2)

    for n in (2, 3, 4, 5):
        basis = gell_mann_basis_sympy(n)
        d = n * n - 1
        m = n - 1
        wdim = 2 * n - 1
        # Exact symbolic rates
        gX = [sp.Integer(1) + eps * sp.Integer(j + 1) for j in range(m)]
        gY = [Lam * gx for gx in gX]
        gamma = gX + gY + [Gamma] + [sp.Integer(1)] * (d - wdim)
        sqg = [sp.sqrt(gx) for gx in gX] + [rtLam * sp.sqrt(gx) for gx in gX] + [rtG] + [sp.Integer(1)] * (d - wdim)

        # Build exact symbolic H = (S_mat + i A_mat) (+) 0_1 + sum_j (cX X_j + cY Y_j)
        H = sp.zeros(n, n)
        s_val = -sp.Rational(4, 3)
        for j in range(m):
            for k in range(m):
                if j == k:
                    H[j, k] = s_val
                else:
                    # S(X_j, X_k) = (gX[j] - gX[k]) / (2 sqrt(gX[j] gX[k]))
                    a_jk = -sp.Integer(2) * sqg[j] * sqg[k] * sp.Pow(gX[j] - gX[k], -1)
                    H[j, k] = s_val + sp.I * a_jk
        inv_fac = sp.sqrt(sp.Rational(n - 1, n))
        cY = sp.Integer(2) * inv_fac * sp.Pow(rtG, -1)
        cX = -sp.Integer(4) * inv_fac * sp.Pow(rtG, -1)
        for j in range(m):
            H += cX * basis[j] + cY * basis[m + j]
        # Verify H is Hermitian
        assert sp.simplify(H - H.H) == sp.zeros(n, n)

        # Compute exact M_coh entries symbolically
        for b in range(d):
            comm = sp.expand(sp.I * (H * basis[b] - basis[b] * H))
            for a in range(d):
                if a >= wdim and b >= wdim:
                    # External rates are all equal to 1 => S_{a,b} = 0 identically!
                    assert gamma[a] == gamma[b]
                    continue
                t_ab = sp.expand(sp.trace(basis[a].H * comm))
                if a == b or gamma[a] == gamma[b] or t_ab == 0:
                    m_ab = sp.Integer(0)
                else:
                    s_ab = (gamma[a] - gamma[b]) * sp.Rational(1, 2) * sp.Pow(sqg[a] * sqg[b], -1)
                    m_ab = sp.cancel(s_ab * t_ab)
                # Verify EXACT identity on XX and YY blocks for ALL eps > 0!
                if (a < m and b < m and a != b) or (m <= a < 2 * m and m <= b < 2 * m and a != b):
                    assert sp.simplify(m_ab - sp.Integer(1)) == 0
                # Verify symbolic limit: first rtG -> oo, then eps -> 0+
                if m_ab == 0:
                    lim_final = sp.Integer(0)
                else:
                    lim_g = sp.limit(m_ab, rtG, sp.oo)
                    lim_final = sp.limit(lim_g, eps, 0, dir="+")
                expected = sp.Integer(1) if (a < wdim and b < wdim and a != b) else sp.Integer(0)
                assert sp.simplify(lim_final - expected) == 0
        limits[n] = wdim - 1  # = 2N - 2
    return limits


def verify_n3_witness_and_full_lindblad_gamma2() -> dict[str, object]:
    """Check 6 & 8: First-principles verification of the N = 3 GNS-detailed-balance
    Gell-Mann witness (r = [10,10,10,10,20,11,22,100], q = [-420,-3300,0,-42,21,-42,21,-140]):
    - Exact Lindblad superoperator L = -i[H, .] + sum_a gamma_a D_{L_a} on C^{3x3},
    - Exact GNS detailed balance wrt sigma = I_3 / 3 (L_a = L_a^* => self-adjoint dissipator),
    - Exact operator-space identity Gamma_2^coh(E_a, E_b) = (1/2) sqrt(gamma_a gamma_b) M_coh(a,b)
      Wait: in the normalized inner product <X, Gamma_2^coh(Y)> = (1/2) <X, [L_diss, L_H](Y)>,
      checking the exact Hadamard-Adjoint formula on all 64 pairs (a, b)!
    - Exact integer matrix witM, Rayleigh quotient 129258, K=1 shifted Cholesky+DD
      decomposition witM + 40000*I_8 = R^T R + Rem, and all 8 Sylvester principal minors > 0!"""
    lam = [
        sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
        sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]]),
        sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, -2]]) * sp.sqrt(sp.Rational(1, 3)),
    ]
    inv_rt2 = sp.sqrt(sp.Rational(1, 2))
    E3 = [L * inv_rt2 for L in lam]
    verify_orthonormal_hermitian(E3, 3)

    r_list = [10, 10, 10, 10, 20, 11, 22, 100]
    q_list = [-420, -3300, 0, -42, 21, -42, 21, -140]
    gamma = [sp.Integer(r_list[a] ** 2) if a < 7 else sp.Integer(3 * r_list[7] ** 2) for a in range(8)]
    sqg = [sp.Integer(r_list[a]) if a < 7 else sp.Integer(r_list[7]) * sp.sqrt(sp.Integer(3)) for a in range(8)]

    H = sp.zeros(3, 3)
    for c in range(8):
        coeff = sp.Integer(q_list[c]) if c < 7 else sp.Integer(q_list[7]) * sp.sqrt(sp.Integer(3))
        H += coeff * E3[c]
    assert sp.simplify(H - H.H) == sp.zeros(3, 3)

    # First-principles GKSL dissipator L_0(X) = sum_a gamma_a (E_a X E_a - 1/2 {E_a^2, X})
    # Since every Gell-Mann jump operator E_a is Hermitian, L_0 is strictly self-adjoint
    # (GNS detailed balance wrt sigma = I_3 / 3) and unital (L_0(I_3) = 0).
    def L0_op(X: sp.Matrix) -> sp.Matrix:
        out = sp.zeros(3, 3)
        for a in range(8):
            ea = E3[a]
            ea2 = ea * ea
            out += gamma[a] * (ea * X * ea - sp.Rational(1, 2) * (ea2 * X + X * ea2))
        return sp.expand(out)

    def L_H_op(X: sp.Matrix) -> sp.Matrix:
        return sp.expand(sp.I * (H * X - X * H))

    # Verify exact unitality and GNS detailed balance (self-adjointness under Tr(A^H B))
    assert L0_op(sp.eye(3)) == sp.zeros(3, 3)
    L0_E = [L0_op(E3[b]) for b in range(8)]
    for a in range(8):
        for b in range(a, 8):
            lhs_db = sp.expand(sp.trace(E3[a].H * L0_E[b]))
            rhs_db = sp.expand(sp.trace(L0_E[a].H * E3[b]))
            assert sp.expand(lhs_db - rhs_db) == 0

    # Verify exact Hadamard-Adjoint matrix M_coh(a, b) = S_{a,b} * Tr(E_a [iH, E_b])
    M_coh = sp.zeros(8, 8)
    for b in range(8):
        lhb = L_H_op(E3[b])
        for a in range(8):
            t_ab = sp.expand(sp.trace(E3[a].H * lhb))
            s_ab = (gamma[a] - gamma[b]) * sp.Rational(1, 2) * sp.Pow(sqg[a] * sqg[b], -1)
            M_coh[a, b] = sp.expand(s_ab * t_ab)

    # First-principles 24 x 24 complete Bakry-Emery Choi pencil verification:
    #   Gamma_1(X, Y) = (1/2) (L_0(X^H Y) - L_0(X^H) Y - X^H L_0(Y))
    #   Gamma_2^coh(-H)(X, Y) = (1/2) (-delta_H(Gamma_1(X,Y)) + Gamma_1(delta_H(X),Y) + Gamma_1(X,delta_H(Y)))
    # Verify exact 24 x 24 equalities G_1 = (1/2) D^H D and G_2^coh(-H) = (1/2) D^H (M_coh (x) I_3) D!
    def gamma1_from_L0(X: sp.Matrix, Y: sp.Matrix) -> sp.Matrix:
        return sp.expand(
            sp.Rational(1, 2) * (L0_op(X.H * Y) - L0_op(X.H) * Y - X.H * L0_op(Y))
        )

    D_blocks = [
        [sp.expand(sqg[a] * (E3[a] * E3[p] - E3[p] * E3[a])) for p in range(8)]
        for a in range(8)
    ]
    LH_E = [L_H_op(E3[p]) for p in range(8)]
    for p in range(8):
        for q in range(p, 8):
            # G_1(p, q) from L_0 vs (1/2) sum_a D_{a,p}^H D_{a,q}
            g1_pq = gamma1_from_L0(E3[p], E3[q])
            g1_rhs = sp.zeros(3, 3)
            for a in range(8):
                g1_rhs += sp.Rational(1, 2) * (D_blocks[a][p].H * D_blocks[a][q])
            assert sp.expand(g1_pq - g1_rhs) == sp.zeros(3, 3)

            # G_2^coh(-H)(p, q) from Gamma_1 & delta_{-H} vs (1/2) sum_{a,b} M_coh(a,b) D_{a,p}^H D_{b,q}
            g2_lhs = sp.expand(
                sp.Rational(1, 2)
                * (
                    -L_H_op(g1_pq)
                    + gamma1_from_L0(LH_E[p], E3[q])
                    + gamma1_from_L0(E3[p], LH_E[q])
                )
            )
            g2_rhs = sp.zeros(3, 3)
            for a in range(8):
                for b in range(8):
                    if M_coh[a, b] != 0:
                        g2_rhs += sp.Rational(1, 2) * M_coh[a, b] * (D_blocks[a][p].H * D_blocks[b][q])
            assert sp.expand(g2_lhs - g2_rhs) == sp.zeros(3, 3)

    # Scale by (2200/21) * sqrt(2) -> exact integer matrix witM!
    scale = sp.Rational(2200, 21) * sp.sqrt(sp.Integer(2))
    M_int = sp.Matrix(8, 8, lambda a, b: sp.expand(scale * M_coh[a, b]))
    assert all(M_int[a, b].is_Integer for a in range(8) for b in range(8))

    expected_M_int = sp.Matrix([
        [0, 0, 0, 0, -3300, -210, -3840, 0],
        [0, 0, 0, 0, -1650, -420, 1920, 0],
        [0, 0, 0, 0, -3300, 210, 3840, 0],
        [0, 0, 0, 0, 33000, 33000, 38400, 32890],
        [-3300, -1650, -3300, 33000, 0, 27900, 33000, 32560],
        [-210, -420, 210, 33000, 27900, 0, 33000, 29879],
        [-3840, 1920, 3840, 38400, 33000, 33000, 0, 29516],
        [0, 0, 0, 32890, 32560, 29879, 29516, 0],
    ])
    assert M_int == expected_M_int
    assert M_int == M_int.T
    assert sp.trace(M_int) == 0

    # Rayleigh check
    v = sp.Matrix([0, 0, 0, 1, 1, 1, 1, 1])
    num_rq = (v.T * M_int * v)[0]
    den_rq = (v.T * v)[0]
    assert num_rq == sp.Integer(646290)
    assert den_rq == sp.Integer(5)
    rq = sp.Rational(int(num_rq), int(den_rq))
    assert rq == sp.Integer(129258)

    # Shifted K = 1 Cholesky + diagonal dominance certificate for mu = 40000
    mu = sp.Integer(40000)
    R_chol = sp.Matrix([
        [199, 0, 0, 0, -17, -1, -19, 0],
        [0, 199, 0, 0, -8, -2, 10, 0],
        [0, 0, 199, 0, -17, 1, 19, 0],
        [0, 0, 0, 199, 166, 166, 193, 165],
        [0, 0, 0, 0, 106, 3, 9, 48],
        [0, 0, 0, 0, 0, 109, 8, 21],
        [0, 0, 0, 0, 0, 0, 34, -90],
        [0, 0, 0, 0, 0, 0, 0, 37],
    ])
    A = M_int + mu * sp.eye(8)
    Rem = A - R_chol.T * R_chol
    assert Rem == Rem.T
    margins = [
        int(Rem[i, i]) - sum(abs(int(Rem[i, j])) for j in range(8) if j != i)
        for i in range(8)
    ]
    assert min(margins) == 128 and all(m > 0 for m in margins)

    # Also verify all 8 Sylvester leading principal minors of A = M_int + 40000*I_8 are strictly positive!
    minors = [A[:k, :k].det(method="berkowitz") for k in range(1, 9)]
    assert all(m > 0 for m in minors)

    cert_ratio = sp.Rational(129258, 40000)
    assert cert_ratio == sp.Rational(64629, 20000)
    assert cert_ratio > sp.Integer(3)

    return {
        "rq": int(rq),
        "mu": int(mu),
        "cert_ratio": cert_ratio,
        "min_dd_margin": min(margins),
        "all_minors_pos": True,
    }


def verify_n4_gell_mann_beats_wh4_ceiling() -> dict[str, object]:
    """Check 7: Exact zero-float finite witness in N = 4 Gell-Mann DB proving
    R_4^{GM,DB} > 5 = psi(4) - 1 >= sup_{all chiral WH} R_4^WH via rational Rayleigh
    quotient + Sylvester leading principal minors on the 15x15 exact matrix!"""
    basis = gell_mann_basis_sympy(4)
    verify_orthonormal_hermitian(basis, 4)
    d = 15
    m = 3
    wdim = 7
    # Choose rational squares: rX = [20, 21, 22], rY = [40, 42, 44], r_D0 = 200*sqrt(3)?
    # Better: gamma_X = [100, 101, 102]^2 / 100^2 => just integer squares!
    # For N=4: H_3 = diag(1,1,1,-3)/sqrt(12), fac = sqrt(4/3) = 2/sqrt(3)!
    # So choosing gamma(H_3) = 3 * r7^2 makes sqrt(Gamma) * fac = r7*sqrt(3) * (2/sqrt(3)) = 2*r7 (PURE INTEGER!!)!
    rX = [100, 101, 102]
    rY = [200, 202, 204]
    r7 = 10000  # Gamma_eff = 3 * (10000/100)^2 = 30000!
    r_ext = 100
    gamma = (
        [sp.Integer(r * r) for r in rX]
        + [sp.Integer(r * r) for r in rY]
        + [sp.Integer(3 * r7 * r7)]
        + [sp.Integer(r_ext * r_ext)] * (d - wdim)
    )
    sqg = (
        [sp.Integer(r) for r in rX]
        + [sp.Integer(r) for r in rY]
        + [sp.Integer(r7) * sp.sqrt(sp.Integer(3))]
        + [sp.Integer(r_ext)] * (d - wdim)
    )
    # Build exact H from W_0 formula (all sqrt(3) cancel!)
    H = sp.zeros(4, 4)
    s_val = -sp.Rational(4, 3)
    for j in range(m):
        for k in range(m):
            if j == k:
                H[j, k] = s_val
            else:
                # S(X_j, X_k) = (rX[j]^2 - rX[k]^2) / (2 rX[j] rX[k])
                a_jk = -sp.Rational(2 * rX[j] * rX[k], rX[j] ** 2 - rX[k] ** 2)
                H[j, k] = s_val + sp.I * a_jk
    # Gamma_eff = 3 * (r7 / r_ext)^2 = 3 * 30^2 = 2700; sqrt(Gamma_eff) * sqrt(4/3) = 2 * 30 = 60!
    # cY = 2 / 60 = 1/30, cX = -4 / 60 = -1/15
    cY = sp.Rational(r_ext, r7)
    cX = -sp.Rational(2 * r_ext, r7)
    for j in range(m):
        H += cX * basis[j] + cY * basis[m + j]
    assert sp.expand(H - H.H) == sp.zeros(4, 4)

    M = sp.zeros(d, d)
    for b in range(d):
        comm = sp.expand(sp.I * (H * basis[b] - basis[b] * H))
        for a in range(d):
            if gamma[a] == gamma[b]:
                M[a, b] = sp.Integer(0)
            else:
                t_ab = sp.expand(sp.trace(basis[a].H * comm))
                s_ab = (gamma[a] - gamma[b]) * sp.Rational(1, 2) * sp.Pow(sqg[a] * sqg[b], -1)
                M[a, b] = sp.expand(s_ab * t_ab)
    # Verify exact block structure:
    #   M = [[M_W0, B], [B^T, 0_8]]
    # where M_W0 in Q^{7x7} is pure Rational, M_{ext,ext} = 0 identically,
    # and B * B^T in Q^{7x7} is ALSO pure Rational (every external column carries
    # a single radical factor 1/sqrt(2) or 1/sqrt(6) that squares to a rational)!
    assert M == M.T
    assert sp.trace(M) == 0
    M_W0 = M[:wdim, :wdim]
    B = M[:wdim, wdim:]
    M_ext = M[wdim:, wdim:]
    assert M_ext == sp.zeros(d - wdim, d - wdim)
    assert all(M_W0[a, b].is_Rational for a in range(wdim) for b in range(wdim))
    BBT = sp.Matrix(wdim, wdim, lambda a, b: sp.expand((B * B.T)[a, b]))
    assert all(BBT[a, b].is_Rational for a in range(wdim) for b in range(wdim))

    # Rayleigh vector v = (1,1,1, 1,1,1, 1, 0,...,0) supported on W_0 (dim 7)
    v = sp.Matrix([1] * wdim)
    rq = sp.expand((v.T * M_W0 * v)[0] * sp.Rational(1, wdim))
    assert rq.is_Rational
    # Certify M + mu * I_15 > 0 for mu = 11/10 via the exact rational Schur complement
    #   S_mu = M_W0 + mu * I_7 - (1/mu) * B * B^T  in Q^{7x7}!
    mu = sp.Rational(11, 10)
    S_mu = M_W0 + mu * sp.eye(wdim) - sp.Pow(mu, -1) * BBT
    assert all(S_mu[a, b].is_Rational for a in range(wdim) for b in range(wdim))
    _, D_mat = S_mu.LDLdecomposition()
    assert all(D_mat[i, i] > 0 for i in range(wdim))
    cert_ratio = sp.expand(rq * sp.Pow(mu, -1))
    assert cert_ratio.is_Rational and cert_ratio > sp.Integer(5)
    return {"rq": rq, "mu": mu, "cert_ratio": cert_ratio}


def run_all() -> None:
    r1 = verify_chromatic_pinching_identities()
    print("Check 1 (Chromatic Pinching identities c=2,3,4):", r1)
    r2 = verify_dedekind_wh_colorings()
    print("Check 2 (Dedekind psi(N) WH cyclic covers N=2..9):", r2)
    r3 = verify_gell_mann_colorings()
    print("Check 3 (Gell-Mann 1-factorization colorings N=2..8):", r3)
    r4 = verify_exact_rational_N_minus_2_book_proof()
    print("Check 4 (Non-asymptotic N-2 Book proof N=4,5,6):", r4)
    r5 = verify_exact_2N_minus_2_W0_limit()
    print("Check 5 (Exact 2N-2 W_0 symbolic limit N=2,3,4,5):", r5)
    r6 = verify_n3_witness_and_full_lindblad_gamma2()
    print("Check 6 & 8 (N=3 Gell-Mann witness + full commutator + K=1 Cholesky+DD):", r6)
    r7 = verify_n4_gell_mann_beats_wh4_ceiling()
    print("Check 7 (N=4 Gell-Mann DB witness strictly beating psi(4)-1=5):", r7)
    print("ALL ZERO-FLOAT SYMPY CHECKS PASSED!")


if __name__ == "__main__":
    run_all()
