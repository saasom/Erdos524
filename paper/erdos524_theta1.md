# A Constant-Factor Lower Envelope for Random Littlewood Polynomials

**Author:** Sigurd Høystad · **Date:** December 8, 2026  
**LaTeX source:** [erdos524_theta1.tex](erdos524_theta1.tex) · **Lean 4 formalization:** [Final.lean](../Erdos/Problem524/Final.lean)

## Abstract

For $t \in (0,1)$, let $\varepsilon_1(t), \varepsilon_2(t), \dots \in \{-1,+1\}$ be the Rademacher signs given by the binary digits of $t$, and consider the supremum norm on $[-1,1]$ of the degree-$n$ Littlewood polynomial:

$$M_n(t) = \sup_{x \in [-1,1]} \left| \sum_{k=1}^{n} \varepsilon_k(t)\, x^k \right|.$$

*(Starting the polynomial sum at $k = 0$ instead of $k = 1$, as in Erdős 1961 and Letwin–Sawhney, adds a constant sign $\varepsilon_0 \in \{-1, +1\}$ and changes $M_n(t)$ by at most $1 = o(\psi(n))$, leaving all three limits unchanged.)*

Set $a_* = (3\pi^2/4)^{1/3}$ and $\psi(n) = \sqrt{n}\exp(-a_* (\log\log n)^{1/3})$. We prove unconditionally that there exists a single deterministic constant $K_* \in (0, \infty)$ (with $0 < c \le K_* \le C < \infty$) such that, for Lebesgue-almost every $t \in (0,1)$, simultaneously:

1. $\displaystyle \limsup_{n \to \infty} \frac{M_n(t)}{\sqrt{2n\log\log n}} = 1$,
2. $\displaystyle \liminf_{n \to \infty} \frac{M_n(t)}{\psi(n)} = K_*$,
3. and hence $\displaystyle \liminf_{n \to \infty} \frac{\log(M_n(t)/\sqrt{n})}{(\log\log n)^{1/3}} = -a_*$.

Relative to Letwin–Sawhney (`arXiv:2604.19294v1`, 2026) — whose Theorem 1.1 establishes the exact $\liminf = 1$ in the implicit Gaussian-quantile normalization $\sqrt{n}\, F^{-1}(\log^{-1/2} n)$ (where $F(\delta) = \mathbb{P}(\sup_{t \ge 0} |\int_0^1 e^{-st}\, dB_s| \le \delta)$), whose Theorem 1.2 gives the leading asymptotic $\log F(\delta) \sim -\frac{2}{3\pi^2}\log^3(1/\delta)$, and whose Theorem 2.7 proves $\log F(\delta) = -\frac{2}{3\pi^2}\log^3(1/\delta) + O(\log^{5/2}(1/\delta)\sqrt{\log\log(1/\delta)})$ for $\delta \in (0, 1/4)$, leaving an $\exp(O((\log\log n)^{1/6}\sqrt{\log\log\log n}))$ sub-leading multiplicative uncertainty relative to $\psi(n)$ — this proves a positive deterministic $\liminf$ directly at the elementary scale $\psi(n)$, together with independent proofs of Salem–Zygmund's (1954, Theorem 6.1.1) upper envelope and Letwin–Sawhney's logarithmic lower envelope. (Global literature priority beyond the cited references is unknown.) The proof avoids KMT strong approximation, Royen's Gaussian correlation inequality, Šidák's inequality, Anderson's theorem, the Gaussian $(B)$-inequality, prolate spheroidal wave functions, and continuous Brownian motion, and is completely formalized and kernel-checked in Lean 4 (`v4.35.0`, 120 modules) using only `propext`, `Classical.choice`, and `Quot.sound`.

---

## 1. The finite-degree $O(L^2)$ small-ball theorem

Let $g_1, \dots, g_n \stackrel{\text{i.i.d.}}{\sim} N(0,1)$ and define the finite-degree Gaussian Laplace profile

$$G_n(s) = \frac{1}{\sqrt{n}} \sum_{k=1}^{n} g_k e^{-ks/n}, \qquad s \ge 0.$$

**Theorem 1.2 (`finiteGaussSmallBallThetaOne`).** *There exist absolute constants $K, C_0 > 0$ and $L_0 \ge 2$ such that for all $L \ge L_0$ and $n \ge C_0 L^6 e^{4L}$,*

$$\exp\!\left(-\frac{2}{3\pi^2} L^3 - K L^2\right) \le \mathbb{P}\!\left(\sup_{s \ge 0} |G_n(s)| \le e^{-L}\right) \le \exp\!\left(-\frac{2}{3\pi^2} L^3 + K L^2\right).$$

*(In fact, the upper bound holds already with $K = 4 + \pi/\sqrt{2}$, $L_0 = \max(2, \pi/\sqrt{2})$, and $n \ge e^{4L}$.)*

**Why the $L^2\log L$ term cancels identically.** *(Heuristic motivation from the continuum limit: for the continuum Brownian Laplace transform $X(s) = \int_0^\infty e^{-su}\, dW_u$, the Brownian scaling identity $X(L e^t) \stackrel{d}{=} L^{-1/2} X(e^t)$ motivates rescaling by $\sqrt{L}$ at the moving cutoff $s = L$, avoiding the $+\frac{1}{\pi^2} L^2 \log L$ term that would appear in half the log of our Cauchy determinant ceiling at $u = 2L$ on a fixed cutoff $s \ge 1$.)* The Lean proof uses no Brownian motion or continuum scaling law; instead, on the full half-line $s \ge 0$ for the finite-degree process $G_n(s)$, it splits at the **moving cutoff $s = L$** and defines the rescaled finite Gaussian profile directly as $P_L(g; t) = \sqrt{L}\,G_n(L e^t)$ (`longProfile` in `LongAnalyticChart.lean`), converting the target tolerance $e^{-L}$ into $r = \sqrt{L}\,e^{-L}$. For sufficiently large $L$, the choice $u = \log(16/r^2) = 2L - \log L + \log 16$ gives $u \le 3L$ and hence the scalar inequality

$$u + \log u = 2L - \log L + \log 16 + \log(2L - \log L + \log 16) \le 2L + \log 48$$

(`thetaOne_chart_parameters` in `ThetaOneParameters.lean`). Under $n \ge C_0 L^6 e^{4L}$ (ensuring $m(16/r^2)L/n \le 1/2$), `finite_longMesh_det_le` (`FiniteMeshCovariance.lean`) bounds the rescaled finite covariance determinant $\det(I_m + (16/r^2) L\,\Sigma_n(L e^{\tau_i}, L e^{\tau_j}))$ by the regularized Cauchy determinant $(3/2)^m \det(I_m + e^u K(\tau))$. Applying Step 1 to the $2^m$ principal minors bounds that regularized determinant, and `cost_bound` (`ThetaOneLower.lean`) uses $u + \log u \le 2L + \log 48$ to bound the cubic contribution by $\frac{2}{3\pi^2} L^3 + O(L^2)$, cancelling the $L^2\log L$ term identically while the short chart $s \in [0,L]$ needs only $d_0 = O(L)$ raw normalized moments at $s = 0$ (costing $O(L^2)$).

---

## 2. Five self-contained proof steps

1. **Uniform discrete Cauchy determinant upper bound (`cauchyDetUpper`, [CauchyPotentialUpper.lean](../Erdos/Problem524/CauchyPotentialUpper.lean)):**
   Regularize $\log\coth(|x|/2)$ by $h_N(x) = \sum_{j=0}^{N-1} \frac{2}{2j+1} e^{-(2j+1)|x|}$ ($N = \lfloor u \rfloor + 1$) with diagonal $h_N(0) \in [\log u, \log u + 4]$ and mass $A_N = \int h_N \in [\pi^2/2 - 1/u, \pi^2/2]$. Completing a square between the one-sided exponential features $F_{k,t}(s) = \mathbf{1}_{s>t} e^{-k(s-t)}$ and the ramp $R_w(s) = (w-s)\mathbf{1}_{0<s\le w}$ gives, uniformly over all $u \ge 2$, $m \ge 1$, and $t_1, \dots, t_m \ge 0$,
   $$\det(e^u K(t)) \le \exp\!\left(\frac{(u + \log u)^3}{6\pi^2} + 50 u^2\right), \qquad K(t)_{ij} = \frac{1}{e^{t_i} + e^{t_j}}.$$

2. **Moving quantile-grid upper bound (`finiteGaussSmallBall_quantile_upper`, `finiteGaussSmallBallThetaOne_upper`, [CauchyPotentialWitness.lean](../Erdos/Problem524/CauchyPotentialWitness.lean), [ThetaOneUpper.lean](../Erdos/Problem524/ThetaOneUpper.lean)):**
   For every $L \ge \max(2, \pi/\sqrt{2})$ and every integer $n \ge e^{4L}$ (hence also for $n \ge L^6 e^{4L}$), taking $a = \pi/\sqrt{2}$, $H = L + \frac{1}{2}\log(2L)$, and $m = \lfloor L^2/a^2 \rfloor$, the quantile log-times $t_j = 2H - 2a\sqrt{j+1}$ satisfy $s_j = e^{t_j} \ge 2L$ directly. The finite-degree covariance error $|\Sigma_n(i,j) - (s_i+s_j)^{-1}| \le \frac{1}{n} + e^{-4L} \le 2e^{-4L}$ is absorbed directly by the regularized Gaussian Chernoff inequality $e^{-m/2}\mathbb{P}(\|Y\|_\infty \le \delta)\sqrt{\det K} \le \delta^m$, yielding $K = 4 + \pi/\sqrt{2}$ with no tail extension.

3. **Joint independent-copy cube-collision lower bound (`gaussian_cube_collision`, [CubeCollision.lean](../Erdos/Problem524/CubeCollision.lean), [LongAnalyticChart.lean](../Erdos/Problem524/LongAnalyticChart.lean), [ChartCollision.lean](../Erdos/Problem524/ChartCollision.lean), [ThetaOneLower.lean](../Erdos/Problem524/ThetaOneLower.lean)):**
   For any $g \sim N(0, I_n)$, any matrix $Z \in \mathbb{R}^{k \times n}$ (possibly singular), and any measurable good event $B$ with $\mathbb{P}(g \in B) \ge 3/4$, covering the ellipsoid $E = \{v : \|(I+ZZ^\top)^{-1/2}v\|_2 \le 2\sqrt{k}\}$ by half-open unit cubes inside $U = \{v : \|(I+ZZ^\top)^{-1/2}v\|_2 \le 3\sqrt{k}\}$ and applying Cauchy–Schwarz to two independent copies $(x, y) \mapsto (x-y)/\sqrt{2}$ proves
   $$\mathbb{P}\!\left(\|Zg\|_\infty \le \frac{1}{\sqrt{2}},\; \exists x,y \in B,\; g = \frac{x-y}{\sqrt{2}}\right) \ge \frac{1}{4\,(3\sqrt{2\pi e})^k \sqrt{\det(I_k + ZZ^\top)}}.$$
   On the long chart $s \ge L$, we define the rescaled finite Gaussian profile directly as $P_L(g; t) = \sqrt{L}\,G_n(L e^t)$ (`longProfile`), converting the tolerance $e^{-L}$ into $r = \sqrt{L}\,e^{-L}$, expand $P_L(g; t)$ in the log-time offset $u \in [-1/2, 1/2]$ about each slab midpoint $c_j = j + 1/2$ ($0 \le j < b$), retaining $d = \Theta(L)$ Taylor terms (`longPolynomial`), and sample each slab at $M + 1$ cosine nodes $j + 1/2 + \frac{1}{2}\cos(\pi i / M)$ with $M \ge 2\pi e\, d$ (`cosine_mesh_norming`). On the short chart $s \in [0, L]$, we test the $d_0 = O(L)$ raw normalized moments $m_j(g) = \frac{1}{\sqrt{n}}\sum_{k=1}^n g_k (k/n)^j$ (`shortRow`, energy $\le 1$) scaled by $a^{-1} = 2 e^{2L}$ and form $S_{d_0}(g; s) = \sum_{j=0}^{d_0-1} \frac{(-s)^j}{j!} m_j(g)$ (`shortPolynomial_le`). Taking $B = B_{\mathrm{short}} \cap B_{\mathrm{long}} \cap B_{\mathrm{tail}}$ (three good events each of probability $\ge 15/16$, so $\mathbb{P}(B) \ge 3/4$) transfers the uniform short-chart residual $|G_n(s) - S_{d_0}(g; s)|$, the long-chart log-time Taylor remainder, and the far-tail bound ($t \ge b$) to $g = (x-y)/\sqrt{2}$ simultaneously. Applying one joint collision to the $m = b(M+1) = O(L^2)$ long-chart evaluations and $d_0 = O(L)$ short-chart raw moments, separating blocks by Schur complement + Hadamard, and (under $n \ge C_0 L^6 e^{4L}$, ensuring $m(16/r^2)L/n \le 1/2$) bounding the rescaled finite covariance determinant $\det(I_m + (16L/r^2)\Sigma_n)$ by the regularized Cauchy determinant $(3/2)^m \det(I_m + e^u K(\tau))$ (`finite_longMesh_det_le` in `FiniteMeshCovariance.lean`), we expand $\det(I_m + e^u K(\tau))$ into $2^m$ principal minors bounded by Step 1 at $u = \log(16/r^2) = 2L - \log L + \log 16$. For sufficiently large $L$, `thetaOne_chart_parameters` (`ThetaOneParameters.lean`) gives $u \le 3L$ and $u + \log u \le 2L + \log 48$, which `cost_bound` (`ThetaOneLower.lean`) uses to bound the cubic contribution by $\frac{2}{3\pi^2} L^3 + O(L^2)$, yielding absolute constants $K, C_0 > 0$ and $L_0 \ge 2$ giving $\exp(-\frac{2}{3\pi^2}L^3 - KL^2)$ for all $L \ge L_0$ and $n \ge C_0 L^6 e^{4L}$.

4. **Fourth-order finite-degree Lindeberg transfer & $\Theta(1)$ Borel–Cantelli assembly ([FiniteLindeberg.lean](../Erdos/Problem524/FiniteLindeberg.lean), [EndpointMesh.lean](../Erdos/Problem524/EndpointMesh.lean), [ContinuumComparison.lean](../Erdos/Problem524/ContinuumComparison.lean), [SingleDegreeTransfer.lean](../Erdos/Problem524/SingleDegreeTransfer.lean), [ThetaOneTransfer.lean](../Erdos/Problem524/ThetaOneTransfer.lean), [ThetaOneDense.lean](../Erdos/Problem524/ThetaOneDense.lean), [ThetaOneSparse.lean](../Erdos/Problem524/ThetaOneSparse.lean), [ThetaOneAssembly.lean](../Erdos/Problem524/ThetaOneAssembly.lean)):**
   Fourth-order Lindeberg replacement on a signed endpoint mesh $J$ at radius $r > 0$ with fixed relative slack $\eta > 0$ (comparing radii $r$ and $(1 + \eta)r$) incurs explicit error $C(\eta)(|J|/r)^4 / n$. Taking $t = \log n$, time cutoff $T = 4t^4$, and spacing $d = 1/(16t^2)$ yields $|J| = 2(\lfloor T/d \rfloor + 1) \le 130 (\log n)^6$; in the stretched-exponential radius regime $r_n = c e^{-a(\log\log n)^{1/3}}$ (fixed $a, c > 0$, so $r_n^{-1} \le \log n$ eventually), $|J|/r_n = O((\log n)^7)$, so the quartic comparison error $O((\log n)^{28}/n)$ together with sub-Gaussian oscillation, tail-truncation, and Gaussian pairing errors $O(n e^{-(\log n)^2/2})$ are absorbed into an eventual additive error $n^{-1/2}$. Shifting $x_n = a_*(\log\log n)^{1/3}$ by a fixed constant $\pm B$ turns the $O(L^2)$ remainder into a quadratic gain $\exp(\mp x_n^2)$ around $(\log n)^{-1}$, closing both the dyadic dense-block union bound (eventual lower bound $c\psi(n) \le M_n(t)$) and the stretched independent-block divergence (frequent upper bound $M_n(t) \le C\psi(n)$).

5. **Exact deterministic constant via Kolmogorov's 0–1 law, upper envelope, and logarithmic corollary ([ExactConstant.lean](../Erdos/Problem524/ExactConstant.lean), [WalkLIL.lean](../Erdos/Problem524/WalkLIL.lean), [Basic.lean](../Erdos/Problem524/Basic.lean), [UpperEnvelope.lean](../Erdos/Problem524/UpperEnvelope.lean), [Final.lean](../Erdos/Problem524/Final.lean)):**
   Deleting the first $m$ signs shifts $M_n(t)$ by at most $m$ (replacing them shifts it by at most $2m$; `ExactConstant.lean` uses deletion), and $m/\psi(n) \to 0$, so the normalized $\liminf$ is tail-measurable and collapses by Kolmogorov's 0–1 law to a single deterministic constant $K_* \in (0, \infty)$ almost surely. For the upper envelope, Lean proves the scalar two-sided LIL for the ordinary walk $S_n$ (`WalkLIL.lean`) and, by alternating-sign invariance, for the alternating walk $\widetilde{S}_n$, uses Abel summation (`Basic.lean`) to bound $|P_n(x)|$ uniformly on $[0, 1]$ and $[-1, 0]$ by the running maxima of $S_m$ and $\widetilde{S}_m$ ($\limsup \le 1$), and evaluates at $x = 1$ ($|S_n| \le M_n$) for the matching $\limsup \ge 1$. Combined, this yields `erdos524_exactConstant` and the sharp logarithmic corollary $-a_*$.

---

## 3. Lean 4 verification table

The eleven public Erdős #524 endpoints marked `(*)` below are printed by [Audit.lean](../Audit.lean) and verified by [check_axioms.py](../scripts/check_axioms.py) to depend on **exact** `[propext, Classical.choice, Quot.sound]` (the reused module `Erdos/Problem1144/HarperBlock.lean` retains a separate `#1144` axiom outside the dependency tree of every `#524` theorem). The other three rows are helper lemmas within their verified dependency closure: `finiteGaussSmallBall_quantile_upper` (explicit $n \ge e^{4L}$ upper bound, wrapped at $n \ge C_0 L^6 e^{4L}$ by `finiteGaussSmallBallThetaOne_upper`) and `gaussian_cube_collision` are unconditional, while `finiteGaussSmallBallThetaOne_lower_of_cauchyUpper` assumes `CauchyDetUpper`, which [Final.lean](../Erdos/Problem524/Final.lean) discharges via `cauchyDetUpper`:

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Uniform Cauchy determinant ceiling | `cauchyDetUpper` `(*)` | [CauchyPotentialUpper.lean](../Erdos/Problem524/CauchyPotentialUpper.lean) |
| Finite-degree Gaussian upper bound ($n \ge e^{4L}$) | `finiteGaussSmallBall_quantile_upper` | [ThetaOneUpper.lean](../Erdos/Problem524/ThetaOneUpper.lean) |
| Independent-copy cube-collision lemma | `gaussian_cube_collision` | [CubeCollision.lean](../Erdos/Problem524/CubeCollision.lean) |
| Finite-degree Gaussian lower bound (from `CauchyDetUpper`) | `finiteGaussSmallBallThetaOne_lower_of_cauchyUpper` | [ThetaOneLower.lean](../Erdos/Problem524/ThetaOneLower.lean) |
| Two-sided $O(L^2)$ Gaussian small-ball law | `finiteGaussSmallBallThetaOne` `(*)` | [Final.lean](../Erdos/Problem524/Final.lean) |
| Salem–Zygmund upper envelope | `erdos524_upperEnvelope` `(*)` | [WalkLIL.lean](../Erdos/Problem524/WalkLIL.lean), [UpperEnvelope.lean](../Erdos/Problem524/UpperEnvelope.lean), [Final.lean](../Erdos/Problem524/Final.lean) |
| Exact deterministic constant lower envelope | `erdos524_theta1_exact_liminf` `(*)`, `erdos524_exactConstant` `(*)` | [ExactConstant.lean](../Erdos/Problem524/ExactConstant.lean), [Final.lean](../Erdos/Problem524/Final.lean) |
| $\Theta(1)$ lower envelope bounds & combined theorem | `erdos524_theta1_bounds` `(*)`, `erdos524_theta1_liminf` `(*)`, `erdos524_theta1` `(*)` | [Final.lean](../Erdos/Problem524/Final.lean) |
| Sharp logarithmic lower envelope & combined theorem | `erdos524_lowerEnvelope_bounds` `(*)`, `erdos524_lowerEnvelope` `(*)`, `erdos524` `(*)` | [Final.lean](../Erdos/Problem524/Final.lean) |
