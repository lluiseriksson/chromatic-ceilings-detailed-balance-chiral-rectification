"""Exploratory numerical survey of Detailed-Balance N = 3 Weyl-Heisenberg
(Conjecture 7.3 from ARR-2026-3W5WK9QANW8BF9FQ) using multi-start BFGS optimization.

This script is strictly exploratory and separated from the exact zero-float proof suite.
"""

from __future__ import annotations

import numpy as np
from scipy.optimize import minimize


def build_wh3_hermitian_pair_structure() -> np.ndarray:
    omega = np.exp(2j * np.pi / 3.0)
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    Z3 = np.diag([1.0, omega, omega**2])
    rep_idx = [(0, 1), (1, 0), (1, 1), (1, 2)]
    U = []
    for a1, a2 in rep_idx:
        W = (np.linalg.matrix_power(X3, a1) @ np.linalg.matrix_power(Z3, a2)) / np.sqrt(3.0)
        U.append((W + W.conj().T) / np.sqrt(2.0))
        U.append(1j * (W - W.conj().T) / np.sqrt(2.0))
    f_wh = np.zeros((8, 8, 8), dtype=float)
    for c in range(8):
        for b in range(8):
            comm = 1j * (U[c] @ U[b] - U[b] @ U[c])
            for a in range(8):
                f_wh[c, a, b] = np.trace(U[a] @ comm).real
    return f_wh


def main(seeds: int = 25) -> None:
    f_wh = build_wh3_hermitian_pair_structure()
    rng = np.random.default_rng(2027)
    best_r = 0.0
    for _ in range(seeds):
        x0 = rng.normal(scale=3.0, size=12)

        def neg_r(x: np.ndarray) -> float:
            lp = np.clip(x[:4], -20.0, 20.0)
            lg = np.repeat(lp, 2)
            T = np.tensordot(x[4:], f_wh, axes=(0, 0))
            S = 2.0 * np.sinh(0.5 * (lg[:, None] - lg[None, :]))
            ev = np.linalg.eigvalsh(S * T)
            if ev[-1] <= 1e-13 or ev[0] >= -1e-13:
                return 0.0
            return -max(ev[-1] / (-ev[0]), (-ev[0]) / ev[-1])

        res = minimize(neg_r, x0, method="BFGS", options={"maxiter": 120})
        if -res.fun > best_r:
            best_r = -res.fun
    print(f"N=3 WH Detailed-Balance best over {seeds} BFGS seeds: R = {best_r:.10f} (conjectured sup = 2)")


if __name__ == "__main__":
    main()
