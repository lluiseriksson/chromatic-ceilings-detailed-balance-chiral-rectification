"""Isolated 35-digit mpmath data generator for Figure 1 (Chromatic Ceilings & Basis Separation).

Kept strictly separate from scripts/verify_zero_float.py so the zero-float AST audit
remains 100% pure. Computes the FULL (N^2 - 1) x (N^2 - 1) Hadamard-Adjoint matrix
M_coh(gamma_{eps,Gamma}, H_{eps,Gamma}) on sl_N(C) at 35 decimal digits and writes
data/fig1_chromatic_separation.json.
"""

from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp
import sympy as sp

mp.mp.dps = 35


def dedekind_psi(n: int) -> int:
    factors = sp.factorint(n)
    res = n
    for p in factors:
        res = (res // p) * (p + 1)
    return int(res)


def gell_mann_basis_mp(n: int) -> list[mp.matrix]:
    """Orthonormal Hermitian Gell-Mann basis of sl_n(C) in 35-digit mpmath, W_0 first."""
    inv_rt2 = mp.mpf(1) / mp.sqrt(2)
    basis: list[mp.matrix] = []
    # X_{j, n-1}
    for j in range(n - 1):
        m = mp.zeros(n, n)
        m[j, n - 1] = inv_rt2
        m[n - 1, j] = inv_rt2
        basis.append(m)
    # Y_{j, n-1}
    for j in range(n - 1):
        m = mp.zeros(n, n)
        m[j, n - 1] = -mp.j * inv_rt2
        m[n - 1, j] = mp.j * inv_rt2
        basis.append(m)
    # H_{n-1}
    d0 = mp.zeros(n, n)
    inv_d0 = mp.mpf(1) / mp.sqrt(mp.mpf(n * (n - 1)))
    for j in range(n - 1):
        d0[j, j] = inv_d0
    d0[n - 1, n - 1] = -mp.mpf(n - 1) * inv_d0
    basis.append(d0)
    # Internal su(n-1) off-diagonals
    for j in range(n - 1):
        for k in range(j + 1, n - 1):
            mx = mp.zeros(n, n)
            mx[j, k] = inv_rt2
            mx[k, j] = inv_rt2
            basis.append(mx)
            my = mp.zeros(n, n)
            my[j, k] = -mp.j * inv_rt2
            my[k, j] = mp.j * inv_rt2
            basis.append(my)
    # Remaining Cartan generators H_1 .. H_{n-2}
    for m_idx in range(1, n - 1):
        dm = mp.zeros(n, n)
        inv_dm = mp.mpf(1) / mp.sqrt(mp.mpf(m_idx * (m_idx + 1)))
        for j in range(m_idx):
            dm[j, j] = inv_dm
        dm[m_idx, m_idx] = -mp.mpf(m_idx) * inv_dm
        basis.append(dm)
    return basis


def hs_inner_real(A: mp.matrix, B: mp.matrix) -> mp.mpf:
    """Real part of Hilbert-Schmidt inner product Tr(A^H B)."""
    n = A.rows
    acc = mp.mpc(0)
    for i in range(n):
        for j in range(n):
            acc += mp.conj(A[i, j]) * B[i, j]
    return mp.re(acc)


def compute_full_w0_curve_n(n: int, eps_list: list[str], gamma_str: str = "1e14") -> list[dict[str, str]]:
    """Compute 35-digit eigenvalues of the FULL (N^2-1) x (N^2-1) matrix
    M_coh(gamma_{eps,Gamma}, H_{eps,Gamma}) on sl_N(C) (including W_0 <-> W_0^perp coupling)."""
    basis = gell_mann_basis_mp(n)
    d = n * n - 1
    m = n - 1
    wdim = 2 * n - 1
    Gamma = mp.mpf(gamma_str)
    rtG = mp.sqrt(Gamma)
    Lam = mp.mpf(4)
    rtLam = mp.mpf(2)
    inv_fac = mp.sqrt(mp.mpf(n - 1) / mp.mpf(n))
    s_val = -mp.mpf(4) / mp.mpf(3)
    cY = mp.mpf(2) * inv_fac / rtG
    cX = -mp.mpf(4) * inv_fac / rtG

    out = []
    for eps_s in eps_list:
        eps = mp.mpf(eps_s)
        gX = [mp.mpf(1) + eps * (j + 1) for j in range(m)]
        gY = [Lam * gx for gx in gX]
        gamma = gX + gY + [Gamma] + [mp.mpf(1)] * (d - wdim)
        sqg = [mp.sqrt(gx) for gx in gX] + [rtLam * mp.sqrt(gx) for gx in gX] + [rtG] + [mp.mpf(1)] * (d - wdim)

        H = mp.zeros(n, n)
        for j in range(m):
            for k in range(m):
                if j == k:
                    H[j, k] = s_val
                else:
                    a_jk = -mp.mpf(2) * sqg[j] * sqg[k] / (gX[j] - gX[k])
                    H[j, k] = s_val + mp.j * a_jk
        for j in range(m):
            H = H + cX * basis[j] + cY * basis[m + j]

        M = mp.zeros(d, d)
        for b in range(d):
            comm = mp.j * (H * basis[b] - basis[b] * H)
            for a in range(b + 1, d):
                if gamma[a] == gamma[b]:
                    continue
                t_ab = hs_inner_real(basis[a], comm)
                s_ab = (gamma[a] - gamma[b]) / (mp.mpf(2) * sqg[a] * sqg[b])
                val = s_ab * t_ab
                M[a, b] = val
                M[b, a] = val

        evals_mat = mp.eigsy(M, eigvals_only=True)
        evals = sorted(evals_mat[i] for i in range(d))
        lam_min = evals[0]
        lam_max = evals[-1]
        ratio = lam_max / (-lam_min)
        out.append({
            "eps": eps_s,
            "Gamma": gamma_str,
            "full_dim": d,
            "lam_max": mp.nstr(lam_max, 15),
            "lam_min": mp.nstr(lam_min, 15),
            "R": mp.nstr(ratio, 15),
            "gap_to_2N_minus_2": mp.nstr((2 * n - 2) - ratio, 10),
        })
    return out


def compute_n3_witness_exact_eigenratio() -> dict[str, str]:
    """Compute 35-digit exact eigenvalues of the Lean-certified N=3 integer witness matrix witM."""
    witM = mp.matrix([
        [0, 0, 0, 0, -3300, -210, -3840, 0],
        [0, 0, 0, 0, -1650, -420, 1920, 0],
        [0, 0, 0, 0, -3300, 210, 3840, 0],
        [0, 0, 0, 0, 33000, 33000, 38400, 32890],
        [-3300, -1650, -3300, 33000, 0, 27900, 33000, 32560],
        [-210, -420, 210, 33000, 27900, 0, 33000, 29879],
        [-3840, 1920, 3840, 38400, 33000, 33000, 0, 29516],
        [0, 0, 0, 32890, 32560, 29879, 29516, 0],
    ])
    evals_mat = mp.eigsy(witM, eigvals_only=True)
    evals = sorted(evals_mat[i] for i in range(8))
    ratio = evals[-1] / (-evals[0])
    return {
        "lam_max": mp.nstr(evals[-1], 15),
        "lam_min": mp.nstr(evals[0], 15),
        "exact_eigenratio": mp.nstr(ratio, 15),
    }


def main() -> None:
    ns = list(range(2, 13))
    panel_a = []
    for n in ns:
        psi_n = dedekind_psi(n)
        gm_lb = 2 * n - 2
        gm_ub = (2 * n - 2) if (n % 2 == 0) else (2 * n)
        wh_ub = psi_n - 1
        book_lb = max(0, n - 2)
        strict_sep = wh_ub < gm_lb
        panel_a.append({
            "N": n,
            "gm_lb": gm_lb,
            "gm_ub": gm_ub,
            "wh_ub": wh_ub,
            "book_lb": book_lb,
            "psi_N": psi_n,
            "even": (n % 2 == 0),
            "strict_basis_separation": strict_sep,
        })

    eps_grid = ["1e-1", "3e-2", "1e-2", "3e-3", "1e-3", "3e-4", "1e-4"]
    panel_b = {
        f"N={n}": compute_full_w0_curve_n(n, eps_grid, gamma_str="1e14")
        for n in (2, 3, 4, 5, 6)
    }

    n3_eig = compute_n3_witness_exact_eigenratio()

    payload = {
        "precision_dps": 35,
        "panel_a_scaling": panel_a,
        "panel_b_w0_convergence": panel_b,
        "certified_witnesses": {
            "N3_GM_DB_lean_certified_lb": "3.231450000000000",
            "N3_GM_DB_lean_exact_rational": "64629/20000",
            "N3_GM_DB_exact_lam_max": n3_eig["lam_max"],
            "N3_GM_DB_exact_lam_min": n3_eig["lam_min"],
            "N3_GM_DB_exact_eigenratio": n3_eig["exact_eigenratio"],
            "N3_WH_universal_ceiling": 3,
            "N4_GM_DB_sympy_exact_rational": "21573485749/3966270000",
            "N4_GM_DB_sympy_certified_lb": "5.43923781008353",
            "N4_WH_universal_ceiling": 5,
        },
    }
    out_path = Path(__file__).resolve().parents[1] / "data" / "fig1_chromatic_separation.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    for k, rows in panel_b.items():
        print(f"  {k}: eps=1e-1 -> R={rows[0]['R']}, eps=1e-4 -> R={rows[-1]['R']} (gap={rows[-1]['gap_to_2N_minus_2']})")
    print("  N3 exact eigenratio:", n3_eig)


if __name__ == "__main__":
    main()
