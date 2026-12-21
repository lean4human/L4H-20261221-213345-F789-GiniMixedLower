# Trace-norm lower bound for Gini-Uniformity entanglement

## Original statement

For every bipartite density matrix $\rho$ with $d=\min(d_A,d_B)\ge2$, $E_G(\rho)\ge1-\sqrt{1-((\max\{\|\rho^{T_A}\|_1,\|R(\rho)\|_1\}-1)/(d-1))^2}$.

## Source or original work

Xue Yang, Yun-Tong Xu, Shao-Ming Fei, Ming-Xing Luo, Quantifying Entanglement Structure via Schmidt Uniformity: A Gini-Based Approach, arXiv first version, December 18, 2026. Page 5, Section III, Theorem 3 and Equation 18, proof on pages 5–6.

## Definitions and assumptions

Both local dimensions are at least two. A normalized coefficient matrix specifies a pure branch. Its Gini value is one minus half the ordered sum of spectral absolute differences divided by the smaller local dimension minus one. The mixed value is the infimum over all finite pure-state ensembles reconstructing the density matrix. The trace norm is the sum of singular values.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section III. Lower bound on the Gini-Uniformity entanglement

https://arxiv.org/pdf/2612.30566v1

Paper 6b2971476e4c0d5aa85e2327 / 22 / trace-norm-lower-bound

SHA-256: eb01477c336868de2bd72a352e32ab1c2e91d8b16478320655b9320af2c6bb65

Page 5, Section III, Theorem 3 and Equation 18, proof on pages 5–6

Theorem 3. For any $d_A\otimes d_B$ state $\rho\in H_A\otimes H_B$, the Gini-Uniformity entanglement satisfies $E_G(\rho)\ge1-\sqrt{1-\left[\frac{\max\{\|\rho^{T_A}\|_1,\|R(\rho)\|_1\}-1}{d-1}\right]^2}$ (18)
