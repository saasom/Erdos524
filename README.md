# Erdős Problem #524 — proved in Lean 4

[![Verify Lean proof](https://github.com/saasom/Erdos524/actions/workflows/verify.yml/badge.svg)](https://github.com/saasom/Erdos524/actions/workflows/verify.yml)

**Human-readable paper:** [Typeset PDF](paper/erdos524_theta1.pdf) ·
[LaTeX source](paper/erdos524_theta1.tex) ·
[Markdown exposition](paper/erdos524_theta1.md)

This repository contains a kernel-checked Lean 4 proof of both the sharp
Salem–Zygmund upper envelope and an unconditional **positive deterministic constant
lower envelope at the elementary scale** for [Erdős Problem #524](https://www.erdosproblems.com/524).

For $t \in (0, 1)$, let $\varepsilon_k(t) \in \{-1, +1\}$ ($k \ge 1$) be the
Rademacher signs given by the binary digits of $t$, and define the supremum norm
of the degree-$n$ Littlewood polynomial on $[-1, 1]$ by

$$M_n(t) = \sup_{x \in [-1, 1]} \left| \sum_{k=1}^{n} \varepsilon_k(t)\, x^k \right|.$$

(Starting the sum at $k = 0$ instead of $k = 1$, as in Erdős 1961 and Letwin–Sawhney, adds a
constant sign $\varepsilon_0 \in \{-1, +1\}$ and changes $M_n(t)$ by at most
$1 = o(\mathrm{elementaryLowerScale}(n))$, leaving all three limits below unchanged.)

Setting

$$\mathrm{lilScale}(n) = \sqrt{2n \log\log n}, \qquad
\mathrm{elementaryLowerScale}(n) = \sqrt{n}\,\exp\!\left(-\left(\frac{3\pi^2}{4}\right)^{1/3} (\log\log n)^{1/3}\right),$$

the main theorem proves that there exists a **single deterministic constant
$K_* \in (0, \infty)$** (with deterministic bounding constants $0 < c \le K_* \le C < \infty$)
such that, for Lebesgue-almost every $t \in (0, 1)$, simultaneously:

1. $\displaystyle \limsup_{n \to \infty} \frac{M_n(t)}{\sqrt{2n \log\log n}} = 1$,
2. $\displaystyle \liminf_{n \to \infty} \frac{M_n(t)}{\sqrt{n}\,\exp\!\left(-(3\pi^2/4)^{1/3}(\log\log n)^{1/3}\right)} = K_*$,
3. and in particular $\displaystyle \liminf_{n \to \infty} \frac{\log(M_n(t)/\sqrt{n})}{(\log\log n)^{1/3}} = -\left(\frac{3\pi^2}{4}\right)^{1/3}$.

### Relation to prior work

- **Upper envelope (`erdos524_upperEnvelope`):** independently proves the classical theorem of
  Salem and Zygmund (1954, Theorem 6.1.1) via the scalar laws of the iterated logarithm for the
  ordinary and alternating walks, Abel summation on $[-1, 1]$, and evaluation at $x = 1$.
- **Logarithmic lower envelope (`erdos524_lowerEnvelope_bounds`, `erdos524_lowerEnvelope`,
  `erdos524`):** independently recovers the sharp logarithmic lower envelope of Letwin and
  Sawhney (`arXiv:2604.19294v1`, 2026). Letwin and Sawhney proved in Theorem 1.1 that
  $\liminf_{n \to \infty} M_n(t) / (\sqrt{n}\, F^{-1}(\log^{-1/2} n)) = 1$ a.s., where
  $F(\delta) = \mathbb{P}(\sup_{t \ge 0} |\int_0^1 e^{-st}\, dB_s| \le \delta)$, established the
  leading small-ball asymptotic $\log F(\delta) \sim -\frac{2}{3\pi^2} \log^3(1/\delta)$ in
  Theorem 1.2, and proved the quantitative estimate
  $\log F(\delta) = -\frac{2}{3\pi^2} \log^3(1/\delta) + O(\log^{5/2}(1/\delta)\sqrt{\log\log(1/\delta)})$
  for $\delta \in (0, 1/4)$ in Theorem 2.7. Inverting Theorem 2.7 at $F(\delta) = \log^{-1/2} n$
  determines $F^{-1}(\log^{-1/2} n)$ relative to
  $\exp(-(3\pi^2/4)^{1/3}(\log\log n)^{1/3})$ up to a sub-leading multiplicative uncertainty of
  $\exp(O((\log\log n)^{1/6}\sqrt{\log\log\log n}))$.
- **Positive deterministic $\liminf$ at the elementary scale (`erdos524_theta1_bounds`,
  `erdos524_theta1_liminf`, `erdos524_theta1`, `erdos524_theta1_exact_liminf`,
  `erdos524_exactConstant`):** by proving two-sided $O(L^2)$-precision finite-degree Gaussian
  small-ball estimates directly (without KMT coupling, Royen's GCI, or prolate/Hankel spectral
  asymptotics) and applying Kolmogorov's 0–1 law, these declarations eliminate the
  $\exp(O((\log\log n)^{1/6}\sqrt{\log\log\log n}))$ sub-leading gap and prove a positive
  deterministic $\liminf = K_* \in (0, \infty)$ directly in the elementary normalization
  $\mathrm{elementaryLowerScale}(n)$. (Global literature priority beyond the cited references is
  unknown.)

All eleven public Erdős #524 endpoints in `Erdos/Problem524/Final.lean` (including all nine
compared theorems in `Challenge.lean`) have no unproved hypotheses and depend on exactly Lean's
three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`. (The reused module
`Erdos/Problem1144/HarperBlock.lean` retains a separate `#1144` axiom,
`completeOneSidedHarperBlock`, that is outside the dependency tree of every `#524` proof.)

## Public theorems

[`Erdos/Problem524/Final.lean`](Erdos/Problem524/Final.lean) proves:

- `erdos524_exactConstant` — combined almost-sure Salem–Zygmund upper envelope (`= 1`) and
  exact deterministic constant lower envelope (`liminf M_n(t)/elementaryLowerScale n = K`
  for a single deterministic constant `0 < K`, proved via Kolmogorov's 0–1 law in
  [`ExactConstant.lean`](Erdos/Problem524/ExactConstant.lean)).
- `erdos524_theta1_exact_liminf` — the exact deterministic constant `liminf = K` on its own.
- `erdos524_theta1` — combined almost-sure Salem–Zygmund upper envelope (`= 1`) and
  two-sided $\Theta(1)$ lower envelope (`c ≤ liminf M_n(t)/elementaryLowerScale n ≤ C`).
- `erdos524_theta1_bounds` — eventually $c \cdot \mathrm{elementaryLowerScale}(n) \le M_n(t)$
  and frequently $M_n(t) \le C \cdot \mathrm{elementaryLowerScale}(n)$ for Lebesgue-a.e. $t \in (0,1)$.
- `erdos524_theta1_liminf` — the $\Theta(1)$ liminf sandwich on its own.
- `erdos524_upperEnvelope` — independent proof of the Salem–Zygmund upper envelope
  `limsup M_n(t)/lilScale n = 1`.
- `erdos524_lowerEnvelope_bounds`, `erdos524_lowerEnvelope`, `erdos524` — independent proof
  of the sharp logarithmic lower envelope and combined theorem deduced directly from
  `erdos524_theta1_bounds`.
- `finiteGaussSmallBallThetaOne` and `cauchyDetUpper` — the finite-degree $O(L^2)$-precision
  Gaussian Laplace small-ball estimate and the uniform Cauchy determinant upper bound.

## Check the statement and model

- [`Erdos/Problem524/Basic.lean`](Erdos/Problem524/Basic.lean) defines `poly`, `partialSum`,
  `alternatingPartialSum`, and the Abel summation inequalities on $[-1, 1]$.
- [`Erdos/Problem524/UpperEnvelope.lean`](Erdos/Problem524/UpperEnvelope.lean) defines `polyMax`,
  `lilScale`, `coefficients`, and the reduction from scalar walk LILs to the uniform upper envelope.
- [`Erdos/Problem524/BinaryDigits.lean`](Erdos/Problem524/BinaryDigits.lean) constructs
  the measure-preserving map `binaryCode : (0, 1) → Omega` sending $t \in (0, 1)$ to its
  i.i.d. binary sign sequence.
- [`Erdos/Problem524/LowerEnvelopeScale.lean`](Erdos/Problem524/LowerEnvelopeScale.lean)
  and [`Erdos/Problem524/ThetaOneTransfer.lean`](Erdos/Problem524/ThetaOneTransfer.lean)
  define `envelopeCritical = (3π²/4)^(1/3)`, `envelopeThreshold`, and `elementaryLowerScale`.
- [`Erdos/Problem524/Final.lean`](Erdos/Problem524/Final.lean) assembles all unconditional
  public theorems.

## Proof architecture

The proof is completely elementary and self-contained — it does **not** use Komlós–Major–Tusnády
(KMT) coupling, Royen's Gaussian correlation inequality, Šidák's inequality, Anderson's
theorem, the Gaussian $(B)$-inequality, prolate spheroidal wave functions, or continuous
Brownian motion:

1. **Uniform discrete Cauchy determinant bound** ([`CauchyPotentialUpper.lean`](Erdos/Problem524/CauchyPotentialUpper.lean)):
   Regularizing $\log\coth(|x|/2)$ by its finite odd-harmonic exponential sum and completing
   a square against a shifted ramp yields, uniformly for every $u \ge 2$, every integer
   $m \ge 1$, and all nodes $t_1, \dots, t_m \ge 0$,
   $$\det(e^u K(t)) \le \exp\!\left(\frac{(u + \log u)^3}{6\pi^2} + 50 u^2\right), \qquad K(t)_{ij} = \frac{1}{e^{t_i} + e^{t_j}}.$$
2. **Moving quantile-grid upper bound** ([`CauchyPotentialWitness.lean`](Erdos/Problem524/CauchyPotentialWitness.lean),
   [`ThetaOneUpper.lean`](Erdos/Problem524/ThetaOneUpper.lean)):
   Evaluating the finite-degree Gaussian Laplace profile directly on a moving quantile mesh
   at original Laplace times $s_i \ge 2L$ gives, for every $L \ge \max(2, \pi/\sqrt{2})$ and
   every integer $n \ge e^{4L}$ (and in particular for $n \ge L^6 e^{4L}$),
   $$\mathbb{P}\!\left(\sup_{s \ge 0} |G_n(s)| \le e^{-L}\right) \le \exp\!\left(-\frac{2}{3\pi^2} L^3 + \left(4 + \frac{\pi}{\sqrt{2}}\right) L^2\right),$$
   with no tail extension required.
3. **Joint independent-copy cube-collision lower bound** ([`CubeCollision.lean`](Erdos/Problem524/CubeCollision.lean),
   [`LongAnalyticChart.lean`](Erdos/Problem524/LongAnalyticChart.lean),
   [`ShortAnalyticChart.lean`](Erdos/Problem524/ShortAnalyticChart.lean),
   [`ChartCollision.lean`](Erdos/Problem524/ChartCollision.lean),
   [`ThetaOneLower.lean`](Erdos/Problem524/ThetaOneLower.lean)):
   For $g \sim N(0, I_n)$, any observation matrix $Z \in \mathbb{R}^{k \times n}$ (possibly
   singular), and any measurable good event $B \subset \mathbb{R}^n$ with
   $\mathbb{P}(g \in B) \ge 3/4$, partitioning $\mathbb{R}^k$ into half-open unit cubes
   covering the $(I_k + ZZ^\top)^{-1/2}$ ellipsoid and applying Cauchy–Schwarz to two
   independent copies $(x, y) \mapsto (x - y)/\sqrt{2}$ proves
   $$\mathbb{P}\!\left(\|Zg\|_\infty \le \frac{1}{\sqrt{2}} \;\wedge\; \exists x, y \in B,\; g = \frac{x - y}{\sqrt{2}}\right) \ge \frac{1}{4\,(3\sqrt{2\pi e})^k \sqrt{\det(I_k + ZZ^\top)}}$$
   without Royen/Šidák/Anderson. Splitting the Laplace profile at the moving cutoff $s = L$,
   `ChartCollision.lean` takes $B = B_{\mathrm{short}} \cap B_{\mathrm{long}} \cap B_{\mathrm{tail}}$
   (three measurable events each of probability $\ge 15/16$, so $\mathbb{P}(B) \ge 3/4$),
   controlling simultaneously the short-chart Taylor remainder on $[0, L]$ ($d_0$ terms),
   the long-chart log-time Taylor remainder of $\sqrt{L}\,G_n(L e^t)$ about each slab midpoint
   $t = j + 1/2$ ($0 \le j < b$, retaining $d$ terms, normed by $M + 1$ cosine samples with
   $M \ge 2\pi e\, d$), and the far tail $t \ge b$. Retaining witnesses $x, y \in B$ transfers
   all three remainder bounds to $g = (x - y)/\sqrt{2}$ by linearity. On the long chart
   $s \ge L$, Lean defines the rescaled finite Gaussian profile directly as
   `longProfile L g t = √L * G_n(L e^t)` ([`LongAnalyticChart.lean`](Erdos/Problem524/LongAnalyticChart.lean)),
   so the target tolerance $|G_n(s)| \le e^{-L}$ becomes $|P_L(g; t)| \le r$ with
   $r = \sqrt{L}\,e^{-L}$. For sufficiently large $L$, the choice
   $u = \log(16/r^2) = 2L - \log L + \log 16$ gives $u \le 3L$ and hence the scalar inequality
   $u + \log u \le 2L + \log 48$ (`thetaOne_chart_parameters` in
   [`ThetaOneParameters.lean`](Erdos/Problem524/ThetaOneParameters.lean)). Under the degree
   condition $n \ge C_0 L^6 e^{4L}$ (ensuring $m(16/r^2)L/n \le 1/2$), `finite_longMesh_det_le`
   ([`FiniteMeshCovariance.lean`](Erdos/Problem524/FiniteMeshCovariance.lean)) bounds the
   rescaled finite covariance determinant
   $\det(I_m + (16/r^2) L\,\Sigma_n(L e^{\tau_i}, L e^{\tau_j}))$ by the regularized Cauchy
   determinant $(3/2)^m \det(I_m + e^u K(\tau))$. Applying Step 1 to the $2^m$ principal minors
   bounds that regularized determinant, and `cost_bound`
   ([`ThetaOneLower.lean`](Erdos/Problem524/ThetaOneLower.lean)) uses the scalar inequality
   $u + \log u \le 2L + \log 48$ to bound the cubic contribution by
   $\frac{2}{3\pi^2}L^3 + O(L^2)$, eliminating the $L^2\log L$ term directly in finite dimensions
   (heuristically motivated by continuum Brownian scaling, without using Brownian motion anywhere
   in the proof). This yields absolute constants $K, C_0 > 0$ and $L_0 \ge 2$ such that for every
   $L \ge L_0$ and every integer $n \ge C_0 L^6 e^{4L}$,
   $$\mathbb{P}\!\left(\sup_{s \ge 0} |G_n(s)| \le e^{-L}\right) \ge \exp\!\left(-\frac{2}{3\pi^2} L^3 - K L^2\right).$$
4. **Finite-degree Lindeberg transfer and $\Theta(1)$ Borel–Cantelli assembly**
   ([`FiniteLindeberg.lean`](Erdos/Problem524/FiniteLindeberg.lean),
   [`EndpointMesh.lean`](Erdos/Problem524/EndpointMesh.lean),
   [`ContinuumComparison.lean`](Erdos/Problem524/ContinuumComparison.lean),
   [`SingleDegreeTransfer.lean`](Erdos/Problem524/SingleDegreeTransfer.lean),
   [`ThetaOneTransfer.lean`](Erdos/Problem524/ThetaOneTransfer.lean),
   [`ThetaOneDense.lean`](Erdos/Problem524/ThetaOneDense.lean),
   [`ThetaOneSparse.lean`](Erdos/Problem524/ThetaOneSparse.lean),
   [`ThetaOneAssembly.lean`](Erdos/Problem524/ThetaOneAssembly.lean)):
   Direct fourth-order Lindeberg comparison on a signed endpoint mesh $J$ at radius $r > 0$
   with fixed relative slack $\eta > 0$ (comparing box probabilities at radius $r$ and enlarged
   radius $(1 + \eta)r$) gives error $C(\eta)(|J|/r)^4 / n$; taking $T = 4(\log n)^4$ and spacing
   $d = 1/(16(\log n)^2)$ gives $|J| = O((\log n)^6)$, and in the stretched-exponential radius
   regime $r = r_n = c\exp(-a(\log\log n)^{1/3})$ (fixed $a, c > 0$, so $r_n^{-1} \le \log n$
   eventually) we obtain $|J|/r_n = O((\log n)^7)$. Hence the quartic comparison error
   $O((\log n)^{28}/n)$ together with sub-Gaussian oscillation, tail-truncation, and two-endpoint
   pairing errors are all absorbed into an eventual $n^{-1/2}$ additive bound. Dyadic dense blocks
   (with maximal increment concentration) and stretched independent sparse blocks then yield
   deterministic constants $0 < c \le C$ at the elementary critical scale.
5. **Exact deterministic constant via Kolmogorov's 0–1 law & upper envelope**
   ([`ExactConstant.lean`](Erdos/Problem524/ExactConstant.lean),
   [`UpperEnvelope.lean`](Erdos/Problem524/UpperEnvelope.lean),
   [`WalkLIL.lean`](Erdos/Problem524/WalkLIL.lean),
   [`Basic.lean`](Erdos/Problem524/Basic.lean)):
   Deleting the first $m$ signs shifts $M_n(t)$ by at most $m$ (replacing them shifts it by at most
   $2m$; `ExactConstant.lean` uses deletion), and $m = o(\mathrm{elementaryLowerScale}(n))$,
   so the normalized $\liminf$ is measurable with respect to the tail $\sigma$-algebra of the
   i.i.d. binary digits; Kolmogorov's 0–1 law collapses the $[c, C]$ sandwich to a single
   deterministic constant $K_* \in (0, \infty)$ almost surely. For the upper envelope, Lean
   proves the scalar LIL for the ordinary walk $S_n$ (`WalkLIL.lean`) and (by alternating-sign
   invariance) for the alternating walk $\widetilde{S}_n$, uses Abel summation (`Basic.lean`)
   to bound $|P_n(x)|$ uniformly on $[0, 1]$ and $[-1, 0]$ by the running maxima of $S_m$ and
   $\widetilde{S}_m$ (giving $\limsup \le 1$), and evaluates at $x = 1$ ($|S_n| \le M_n$) for
   the matching $\limsup \ge 1$. Combined, this gives `erdos524_exactConstant`.

## Reproduce the build and trust audit

The project pins Lean and Mathlib to `v4.35.0` (Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`), uses Lean 4 `module` mode across all
source files, and includes `Challenge.lean`, `Solution.lean`, `comparator.json`,
and `formalization.yaml` for Palomar registry verification; `lake-manifest.json`
records all resolved package commits. With Git, Elan, and Python 3 installed, run:

```sh
sha256sum --check verification/source-snapshot.sha256
lake exe cache get
lake build
lake env lean Audit.lean | tee axiom-audit.txt
python3 scripts/check_axioms.py axiom-audit.txt
```

On macOS, replace `sha256sum --check` with `shasum -a 256 -c`.
[`Audit.lean`](Audit.lean) prints the axiom dependencies of all eleven public
theorems. Every report must contain exactly:

```text
[propext, Classical.choice, Quot.sound]
```

See [REQUIREMENTS.md](REQUIREMENTS.md) and the [verification record](verification/README.md).

## Sources, attribution, and citation

This release packages **120 local Lean module files** (`Challenge.lean`,
`Solution.lean`, `Audit.lean`, `Erdos.lean`, `Erdos/Problem524.lean`, and the
115-module minimal dependency closure of `Erdos.Problem524.Final`), with zero
third-party Lean ports, zero prime number theorem modules, and zero sieve modules.
Module hashes are recorded in [verification/source-snapshot.sha256](verification/source-snapshot.sha256).

The proof reuses 34 probability/independence modules under `Erdos/Problem520/` from
[Erdős #520](https://github.com/saasom/Erdos520) and 28 Rademacher/Gaussian modules under
`Erdos/Problem1144/` from [Erdős #1144](https://github.com/saasom/Erdos1144). See
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), [CITATION.cff](CITATION.cff),
and [LICENSE](LICENSE) (Apache License 2.0).
