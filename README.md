# Erdős Problem #524 — proved in Lean 4

[![Verify Lean proof](https://github.com/saasom/Erdos524/actions/workflows/verify.yml/badge.svg)](https://github.com/saasom/Erdos524/actions/workflows/verify.yml)

**Human-readable paper:** [Typeset PDF](paper/erdos524_theta1.pdf) ·
[LaTeX source](paper/erdos524_theta1.tex) ·
[Markdown exposition](paper/erdos524_theta1.md)

This repository contains a kernel-checked Lean 4 proof of both the sharp
Salem–Zygmund upper envelope and an unconditional **constant-factor $\Theta(1)$
lower envelope** for [Erdős Problem #524](https://www.erdosproblems.com/524).

For $t \in (0, 1)$, let $\varepsilon_k(t) \in \{-1, +1\}$ ($k \ge 1$) be the
Rademacher signs given by the binary digits of $t$, and define the supremum norm
of the degree-$n$ Littlewood polynomial on $[-1, 1]$ by

$$M_n(t) = \sup_{x \in [-1, 1]} \left| \sum_{k=1}^{n} \varepsilon_k(t)\, x^k \right|.$$

Setting

$$\mathrm{lilScale}(n) = \sqrt{2n \log\log n}, \qquad
\mathrm{elementaryLowerScale}(n) = \sqrt{n}\,\exp\!\left(-\left(\frac{3\pi^2}{4}\right)^{1/3} (\log\log n)^{1/3}\right),$$

the main theorem proves that there exists a **single deterministic constant
$K_* \in (0, \infty)$** (and explicit bounding constants $0 < c \le K_* \le C < \infty$)
such that, for Lebesgue-almost every $t \in (0, 1)$, simultaneously:

1. $\displaystyle \limsup_{n \to \infty} \frac{M_n(t)}{\sqrt{2n \log\log n}} = 1$,
2. $\displaystyle \liminf_{n \to \infty} \frac{M_n(t)}{\sqrt{n}\,\exp\!\left(-(3\pi^2/4)^{1/3}(\log\log n)^{1/3}\right)} = K_*$,
3. and in particular $\displaystyle \liminf_{n \to \infty} \frac{\log(M_n(t)/\sqrt{n})}{(\log\log n)^{1/3}} = -\left(\frac{3\pi^2}{4}\right)^{1/3}$.

This determines the lower envelope of $M_n(t)$ up to a single deterministic positive
constant $K_*$ (zero power of $\log\log n$ in the elementary scale), tightening
the $\exp(O((\log\log n)^{1/6}\sqrt{\log\log\log n}))$ sub-leading gap of
Letwin–Sawhney (`arXiv:2604.19294`, 2026). All public theorems have no unproved
hypotheses and depend on exactly Lean's three standard axioms: `propext`,
`Classical.choice`, and `Quot.sound`.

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
- `erdos524_upperEnvelope` — the Salem–Zygmund upper envelope `limsup M_n(t)/lilScale n = 1`.
- `erdos524_lowerEnvelope_bounds`, `erdos524_lowerEnvelope`, `erdos524` — the sharp
  logarithmic lower envelope and combined theorem deduced directly from `erdos524_theta1_bounds`.
- `finiteGaussSmallBallThetaOne` and `cauchyDetUpper` — the finite-degree $O(L^2)$-precision
  Gaussian Laplace small-ball estimate and the uniform Cauchy determinant upper bound.

## Check the statement and model

- [`Erdos/Problem524/Basic.lean`](Erdos/Problem524/Basic.lean) defines `polyMax`, `lilScale`,
  and the one-indexed Rademacher polynomial model.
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
   a square against a shifted ramp yields, uniformly over all $m$ and all nodes $t_i \ge 0$,
   $$\det(e^u K(t)) \le \exp\!\left(\frac{(u + \log u)^3}{6\pi^2} + 50 u^2\right), \qquad K_{ij} = \frac{1}{e^{t_i} + e^{t_j}}.$$
2. **Moving quantile-grid upper bound** ([`CauchyPotentialWitness.lean`](Erdos/Problem524/CauchyPotentialWitness.lean),
   [`ThetaOneUpper.lean`](Erdos/Problem524/ThetaOneUpper.lean)):
   Evaluating the finite-degree Gaussian Laplace profile directly on a moving quantile mesh
   at original Laplace times $t_i \ge 2L$ gives
   $$\mathbb{P}\!\left(\sup_{s \ge 0} |G_n(s)| \le e^{-L}\right) \le \exp\!\left(-\frac{2}{3\pi^2} L^3 + \left(4 + \frac{\pi}{\sqrt{2}}\right) L^2\right)$$
   for $n \ge L^6 e^{4L}$, with no tail extension required.
3. **Independent-copy cube-collision lower bound** ([`CubeCollision.lean`](Erdos/Problem524/CubeCollision.lean),
   [`ChartCollision.lean`](Erdos/Problem524/ChartCollision.lean), [`ThetaOneLower.lean`](Erdos/Problem524/ThetaOneLower.lean)):
   Given two independent copies $Y, Y'$ of a centered Gaussian vector in $\mathbb{R}^k$,
   partitioning $\mathbb{R}^k$ into half-open cubes and applying Cauchy–Schwarz gives
   $$\mathbb{P}(\|Y\|_\infty \le 1) \ge \frac{1}{4\,(3\sqrt{2\pi e})^k \sqrt{\det(I + \Sigma)}}$$
   without Royen/Šidák/Anderson. Splitting the Laplace profile at the moving cutoff $s = L$
   (long chart $s \ge L$ via analytic Taylor/Chebyshev meshes, short chart $s \in [0, L]$ via
   $O(L)$ power-series moments) triggers Brownian scaling $r = \sqrt{L}\,e^{-L}$, so
   $u = 2L - \log L + O(1)$ satisfies $u + \log u = 2L + O(1)$ and **cancels the $L^2\log L$
   term identically**, yielding
   $$\mathbb{P}\!\left(\sup_{s \ge 0} |G_n(s)| \le e^{-L}\right) \ge \exp\!\left(-\frac{2}{3\pi^2} L^3 - K L^2\right)$$
   for $n \ge C_0 L^6 e^{4L}$.
4. **Finite-degree Lindeberg transfer and $\Theta(1)$ Borel–Cantelli assembly**
   ([`FiniteLindeberg.lean`](Erdos/Problem524/FiniteLindeberg.lean),
   [`ThetaOneTransfer.lean`](Erdos/Problem524/ThetaOneTransfer.lean),
   [`ThetaOneDense.lean`](Erdos/Problem524/ThetaOneDense.lean),
   [`ThetaOneSparse.lean`](Erdos/Problem524/ThetaOneSparse.lean),
   [`ThetaOneAssembly.lean`](Erdos/Problem524/ThetaOneAssembly.lean)):
   Direct fourth-order Lindeberg comparison with two-endpoint Gaussian pairing transfers the
   $O(L^2)$ finite-degree small-ball law directly to the actual Rademacher polynomials;
   dyadic dense blocks (with reflection/maximal increments) and stretched sparse blocks
   yield deterministic constants $0 < c \le C$ at the critical scale.
5. **Exact deterministic constant via Kolmogorov's 0–1 law & upper envelope**
   ([`ExactConstant.lean`](Erdos/Problem524/ExactConstant.lean),
   [`UpperEnvelope.lean`](Erdos/Problem524/UpperEnvelope.lean),
   [`WalkLIL.lean`](Erdos/Problem524/WalkLIL.lean)):
   Changing the first $m$ signs shifts $M_n(t)$ by at most $m = o(\mathrm{elementaryLowerScale}(n))$,
   so the normalized $\liminf$ is measurable with respect to the tail $\sigma$-algebra of the
   i.i.d. binary digits; Kolmogorov's 0–1 law collapses the $[c, C]$ sandwich to a single
   deterministic constant $K_* \in (0, \infty)$ almost surely. Combined with the Salem–Zygmund
   LIL $\limsup M_n(t)/\sqrt{2n\log\log n} = 1$, this gives `erdos524_exactConstant`.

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

The proof reuses a small probability subset from [Erdős #520](https://github.com/saasom/Erdos520)
and [Erdős #1144](https://github.com/saasom/Erdos1144). See
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), [CITATION.cff](CITATION.cff),
and [LICENSE](LICENSE) (Apache License 2.0).
