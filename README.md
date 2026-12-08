# Chromatic Commutation Ceilings, Exact $2N-2$ Detailed-Balance Saturation, and Strict Basis Separation in Driven Quantum Markov Semigroups

[![Verify Lean 4 & Zero-Float SymPy](https://github.com/lluiseriksson/chromatic-ceilings-detailed-balance-chiral-rectification/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/chromatic-ceilings-detailed-balance-chiral-rectification/actions/workflows/ci.yml)

Companion formalization, zero-float symbolic verification suite, and LaTeX manuscript for:

> **Lluis Eriksson** (Independent Researcher, Östersund, Sweden)
> *Chromatic Commutation Ceilings, Exact $2N-2$ Detailed-Balance Saturation, and Strict Basis Separation in Driven Quantum Markov Semigroups* (2026).

---

## Main Mathematical Results

Let $\mathcal{L}_t = \delta_{tH} + \mathcal{L}_0$ be a driven GKSL quantum Markov semigroup on $M_N(\mathbb{C})$ with normal orthonormal traceless jump basis $\mathcal{E} = \{L_a\}_{a=1}^{N^2-1}$ of $\mathfrak{sl}_N(\mathbb{C})$, positive rates $\gamma \in \mathbb{R}_{>0}^{N^2-1}$, and traceless Hermitian drive $H \in \mathfrak{su}(N)$. Its asymptotic complete Bakry–Émery chiral curvature rectification ratio $\mathcal{R}(\gamma, H) = \max(\lambda_{\max}(\Mcoh)/|\lambda_{\min}(\Mcoh)|,\, |\lambda_{\min}(\Mcoh)|/\lambda_{\max}(\Mcoh))$ is governed by the Hadamard–Adjoint matrix $\Mcoh(\gamma, H) = \mathbf{S}(\ln\gamma) \circ \operatorname{ad}_{iH}$:

1. **Universal Chromatic Pinching Ceiling & Bipartite Obstruction (Theorem 3.1):**
   Let $G_{\mathcal{E}}$ be the non-commutation graph of $\mathcal{E}$ ($a \sim b \iff [L_a, L_b] \neq 0$). A 4-line real-algebraic pinching identity with $w_r = v - c P_r v$ proves
   $$\mathcal{R}(\gamma, H) \;\le\; \chi(G_{\mathcal{E}}) - 1$$
   for every $(\gamma, H)$, with exact $\pm$-spectral symmetry ($\mathcal{R} = 1$) whenever $G_{\mathcal{E}}$ (or the active support graph) is bipartite ($c=2$).
   - **Dedekind–Hoffman Ceiling for Weyl–Heisenberg (all $N \ge 2$, arbitrary chiral rates):** Covering $\mathbb{Z}_N^2 \setminus \{0\}$ by its $\psi(N) = N\prod_{p\mid N}(1+1/p)$ maximal cyclic subgroups gives $\mathcal{R}_N^{\mathrm{WH}} \le \psi(N) - 1$ ($\mathcal{R}_2 \le 2$, $\mathcal{R}_p^{\mathrm{WH}} \le p$ for prime $p$, $\mathcal{R}_3^{\mathrm{WH}} \le 3$, $\mathcal{R}_4^{\mathrm{WH}} \le 5$).
   - **Vizing–Baranyai Ceiling for Generalized Gell-Mann (all $N \ge 2$, GNS detailed balance):** Cyclic $1$-factorization of $K_N$ plus one Cartan color proves $\mathcal{R}_N^{\mathrm{GM,DB}} \le 2N - 2$ (even $N$) and $\mathcal{R}_N^{\mathrm{GM,DB}} \le 2N$ (odd $N$; exact $\chi(G_{\mathrm{GM}}(3)) = 7$).

2. **Non-Asymptotic Book Proof of Unbounded Detailed-Balance Rectification (Theorem 4.1):**
   For every $N \ge 4$, finite rational rates $\gamma(X_{j,N-1}) = (j+1)^2$, $\gamma_{\mathrm{ext}} \equiv 1$ and reciprocal-kernel Hamiltonian $iH = A \oplus 0_1$ yield **identically** (without limits) $\Mcoh = (J_{N-1} - I_{N-1}) \oplus 0_{N^2-N}$ and $\mathcal{R} = N - 2 \to \infty$ under strict GNS detailed balance and CLSI.

3. **Exact $2N-2$ Detailed-Balance Saturation & Complete Even-$N$ Solution (Theorem 5.1):**
   An explicit one-parameter + Cartan-rate family on the $(2N-1)$-dimensional subspace $W_0 = \operatorname{span}\{X_{j,N-1}, Y_{j,N-1}\}_{j=0}^{N-2} \oplus \mathbb{R} H_{N-1}$ converges in operator norm to $(J_{2N-1} - I_{2N-1}) \oplus 0_{(N-1)^2-1}$, establishing
   $$\mathcal{R}_N^{\mathrm{GM,DB}} = 2N - 2 \quad (\forall\, N \ge 2 \text{ even}), \qquad 2N - 2 \le \mathcal{R}_N^{\mathrm{GM,DB}} \le 2N \quad (\forall\, N \ge 3 \text{ odd}), \qquad \lim_{N\to\infty}\frac{\mathcal{R}_N^{\mathrm{GM,DB}}}{N} = 2.$$

4. **Strict Basis Separation for Every Prime Power $N = p^k \ge 3$ & Kernel-Certified Witnesses (Theorems 6.1–6.2):**
   $$\sup_{\text{all chiral WH}} \mathcal{R}_{p^k}^{\mathrm{WH}} \;\le\; p^k + p^{k-1} - 1 \;<\; 2p^k - 2 \;\le\; \mathcal{R}_{p^k}^{\mathrm{GM,DB}}.$$
   - **$N = 3$ Lean 4 Kernel-Certified Witness:** Pure-integer $8\times 8$ matrix $M_{\mathrm{int}}$ with exact $\sqrt{3}$ cancellation, Rayleigh quotient $129258$, and shifted integer Cholesky + diagonal dominance certificate ($\mu = 40000$, min margin $+128$) proving $\mathcal{R}_3^{\mathrm{GM,DB}} \ge 64629/20000 = 3.23145 > 3 \ge \mathcal{R}_3^{\mathrm{WH}}$ (exact eigenratio $3.2859419$).
   - **$N = 4$ Zero-Float Rational Schur-Complement Witness:** Certifies $\mathcal{R}_4^{\mathrm{GM,DB}} \ge 21573485749 / 3966270000 \approx 5.439238 > 5 = \psi(4) - 1 \ge \mathcal{R}_4^{\mathrm{WH}}$.

5. **Single-Line $N = 3$ Weyl–Heisenberg Ceiling & Open Frontier (Proposition 7.1):**
   Any single-line Hamiltonian in $N=3$ Weyl–Heisenberg induces active graph $K_{2,2,2}$ ($\chi = 3 \implies \mathcal{R} \le 2$), supporting Conjecture 7.3 of `ARR-2026-3W5WK9QANW8BF9FQ`.

---

## Repository Structure

| Path | Purpose |
| :--- | :--- |
| `lean/ChromaticDetailedBalance.lean` | 24 standalone zero-Mathlib Lean 4.36.0 theorems (`0 sorry`, `0 native_decide`, `-DwarningAsError=true`) |
| `lean/AuditAxioms.lean` | Programmatic `#print axioms` audit for all 24 Lean 4 theorems (core axioms only) |
| `scripts/verify_zero_float.py` | AST-audited zero-float exact SymPy verifier (full $24\times 24$ GKSL Choi pencil, GNS-DB, $N=2..5$ symbolic $W_0$ limits, $N=3$ & $N=4$ witnesses) |
| `tests/test_chromatic_rectification.py` | 8-test `pytest` suite including strict zero-float / zero-true-division AST gate |
| `scripts/compute_fig1_coords.py` | Isolated 35-digit `mpmath` generator for full $(N^2-1)\times(N^2-1)$ convergence data |
| `data/fig1_chromatic_separation.json` | 35-digit coordinates for Figure 1 and Table 1 |
| `scripts/explore_wh3_db.py` | Reproducible exploratory multi-start BFGS survey of $N=3$ detailed-balance Weyl–Heisenberg |
| `paper/main.tex` & `paper/references.bib` | Complete LaTeX source of the manuscript |

---

## Reproducing All Verifications

### 1. Lean 4.36.0 Formal Proofs & Axiom Audit
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

### 2. Zero-Float Exact SymPy Suite & AST Gate (`8/8 PASSED`)
```bash
PYTHONPATH=. pytest -v tests/test_chromatic_rectification.py
```

### 3. Regenerate 35-Digit Figure 1 Data & Exploratory $N=3$ WH-DB Survey
```bash
python scripts/compute_fig1_coords.py
python scripts/explore_wh3_db.py
```

---

## License & Attribution

- Code & Lean 4 formalization: **MIT License** (see `LICENSE`).
- Manuscript (`paper/main.tex`): **CC-BY-4.0**.
- Transparent AI disclosure: Developed by Lluis Eriksson in collaboration with Google Antigravity, with every mechanized theorem and exact symbolic certificate independently verified by the Lean 4.36.0 kernel and zero-float SymPy computation.
