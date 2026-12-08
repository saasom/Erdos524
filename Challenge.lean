/-
Copyright 2026 Sigurd Høystad.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Erdős Problem 524 — Palomar Challenge Surface

This Challenge module states the main unconditional theorems of the Lean 4 formalization of
Erdős Problem #524 (`erdosproblems.com/524`), using only Lean core and canonical Mathlib.

## Mathematical summary

For $t \in (0, 1)$, let $t = \sum_{k \ge 1} b_k(t) 2^{-k}$ be the binary expansion (choosing the
terminating expansion at dyadic rationals) and set $\varepsilon_k(t) = (-1)^{b_k(t)} \in \{-1, +1\}$
(here `binaryCode t (k - 1)` is `true` for $b_k(t) = 0$ and `false` for $b_k(t) = 1$, giving
`coefficients (binaryCode t) k = ε_k(t)` for $k \ge 1$). Consider the Littlewood polynomials
$$P_n(t; x) = \sum_{k=1}^{n} \varepsilon_k(t)\, x^k, \qquad
M_n(t) = \sup_{x \in [-1, 1]} |P_n(t; x)|.$$
Starting the sum at $k = 0$ instead of $k = 1$ (as in Erdős 1961 and Letwin–Sawhney) adds a
constant sign $\varepsilon_0 \in \{-1, +1\}$, which changes $M_n(t)$ by at most $1 = o(\psi(n))$
and therefore leaves all upper- and lower-envelope limits unchanged.

Erdős (1961, p. 253) recorded the question of the almost-everywhere order of magnitude of $M_n(t)$
for Lebesgue-almost every $t \in (0, 1)$, crediting the lower-envelope question to Salem and
Zygmund (1954, §6.1) and noting an unpublished lower bound of his own (with Chung 1948,
*Trans. Amer. Math. Soc.* 64, 205–233, giving the classical random-walk lower envelope). Salem and
Zygmund (1954, Theorem 6.1.1) established the upper envelope
$\limsup_{n \to \infty} M_n(t) / \sqrt{2 n \log \log n} = 1$ a.s., and Letwin and Sawhney
(`arXiv:2604.19294v1`, 2026) resolved the lower envelope at the leading stretched-exponential
scale. In particular, Letwin and Sawhney proved (Theorem 1.1) that
$\liminf_{n \to \infty} M_n(t) / (\sqrt{n}\, F^{-1}(\log^{-1/2} n)) = 1$ a.s. in the implicit
Gaussian-quantile normalization
$F(\delta) = \mathbb{P}(\sup_{t \ge 0}|\int_0^1 e^{-st}\,dB_s| \le \delta)$,
established the leading small-ball asymptotic
$\log F(\delta) \sim -\frac{2}{3\pi^2}\log^3(1/\delta)$ (Theorem 1.2), and proved the
quantitative estimate (Theorem 2.7)
$\log F(\delta) = -\frac{2}{3\pi^2}\log^3(1/\delta)
  + O(\log^{5/2}(1/\delta)\sqrt{\log\log(1/\delta)})$ for $\delta \in (0, 1/4)$,
yielding the sharp logarithmic exponent $-(3\pi^2/4)^{1/3}(\log\log n)^{1/3}$ up to a
sub-leading multiplicative factor of $\exp(O((\log\log n)^{1/6}\sqrt{\log\log\log n}))$.

This formalization combines independent Lean 4 reproofs of the Salem–Zygmund upper envelope
and the Letwin–Sawhney logarithmic lower envelope with a new proof establishing a **positive
deterministic $\liminf$ constant** $K_* \in (0, \infty)$ directly in the elementary
normalization $\psi(n) = \sqrt{n}\exp(-(3\pi^2/4)^{1/3}(\log\log n)^{1/3})$:

- `erdos524_upperEnvelope`: independent proof of Salem–Zygmund's upper envelope
  $\limsup_{n\to\infty} M_n(t) / \sqrt{2 n \log\log n} = 1$ a.e.
- `erdos524_theta1_bounds`, `erdos524_theta1_liminf`, `erdos524_theta1`: deterministic
  constants $0 < c \le C < \infty$ bounding $\liminf_{n\to\infty} M_n(t) / \psi(n)$ from
  both sides a.e.
- `erdos524_theta1_exact_liminf`, `erdos524_exactConstant`: via Kolmogorov's 0–1 law, a
  single deterministic constant $K_* \in (0, \infty)$ such that
  $\liminf_{n\to\infty} M_n(t) / \psi(n) = K_*$ a.e., simultaneously with the upper
  envelope $= 1$.
- `erdos524_lowerEnvelope_bounds`, `erdos524_lowerEnvelope`, `erdos524`: independent proof
  of the sharp logarithmic lower envelope
  $\liminf_{n\to\infty} \log(M_n(t)/\sqrt{n}) / (\log\log n)^{1/3} = -(3\pi^2/4)^{1/3}$ a.e.,
  combined with the upper envelope.

Every theorem below is proved unconditionally in `Solution.lean` using only Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace Erdos.Problem1144

/-- Coin-flip sample space, indexed by natural numbers. -/
abbrev Omega := ℕ → Bool

/-- Rademacher sign attached to the coordinate `p`. -/
def eps (omega : Omega) (p : ℕ) : ℝ :=
  if omega p then 1 else -1

end Erdos.Problem1144

namespace Erdos.Problem524

open Erdos.Problem1144

/-- The one-indexed polynomial sum `∑_{k=1}^n a_k x^k`. -/
noncomputable def poly (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, a (k + 1) * x ^ (k + 1)

/-- Coordinate zero is the first binary digit of `x ∈ (0, 1)`. `true` encodes digit `0`
(sign `+1`) and `false` encodes digit `1` (sign `-1`), using the terminating binary
expansion at dyadic rationals. -/
noncomputable def binaryCode (x : ℝ) : ℕ → Bool
  | 0 => decide (x < 1/2)
  | k+1 => binaryCode (if x < 1/2 then 2*x else 2*x-1) k
termination_by k => k

/-- One-indexed Rademacher polynomial coefficients:
`coefficients w k = eps w (k - 1)` for `k ≥ 1`. -/
def coefficients (w : Omega) (k : ℕ) : ℝ := if k = 0 then 0 else eps w (k-1)

/-- Uniform supremum norm `M_n = sup_{x ∈ [-1, 1]} |∑_{k=1}^n a_k x^k|`. -/
noncomputable def polyMax (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x => |poly a n x|) '' Icc (-1) 1)

/-- Salem–Zygmund upper-envelope scale `√(2 n log log n)`. -/
noncomputable def lilScale (n : ℕ) : ℝ := Real.sqrt (((2 : ℕ) : ℝ) * n * Real.log (Real.log n))

/-- Lower-envelope logarithmic scale `(log log n)^{1/3}`. -/
noncomputable def envelopeScale (n : ℕ) : ℝ := (Real.log (Real.log n)) ^ ((1:ℝ)/3)

/-- Critical lower-envelope constant `(3 π² / 4)^{1/3}`. -/
noncomputable def envelopeCritical : ℝ := (3 * Real.pi^2 / 4) ^ ((1:ℝ)/3)

/-- Parameterized lower-envelope threshold `√n · exp(-a (log log n)^{1/3})`. -/
noncomputable def envelopeThreshold (a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt n * Real.exp (-a * envelopeScale n)

/-- Elementary critical lower-envelope scale `√n · exp(-(3 π² / 4)^{1/3} (log log n)^{1/3})`. -/
noncomputable def elementaryLowerScale (n : ℕ) : ℝ := envelopeThreshold envelopeCritical n

/-- The sharp Salem–Zygmund upper envelope on `(0, 1)`:
`limsup_{n → ∞} M_n(t) / √(2 n log log n) = 1` for Lebesgue-a.e. `t ∈ (0, 1)`. -/
theorem erdos524_upperEnvelope :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 := by
  sorry

/-- Unconditional `Θ(1)` constant-factor elementary lower envelope bounds for
Erdős Problem #524: deterministic constants `0 < c ≤ C` such that for Lebesgue-a.e.
`t ∈ (0, 1)`, eventually `c * elementaryLowerScale n ≤ M_n(t)` and frequently
`M_n(t) ≤ C * elementaryLowerScale n`. -/
theorem erdos524_theta1_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      (∀ᶠ n in atTop, c * elementaryLowerScale n ≤ polyMax (coefficients (binaryCode t)) n) ∧
      (∃ᶠ n in atTop, polyMax (coefficients (binaryCode t)) n ≤ C * elementaryLowerScale n) := by
  sorry

/-- Unconditional `Θ(1)` constant-factor `liminf` theorem for Erdős Problem #524. -/
theorem erdos524_theta1_liminf :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      c ≤ liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ≤ C := by
  sorry

/-- Combined unconditional Erdős Problem #524 `Θ(1)` theorem: upper envelope `= 1`
and lower envelope bounded between deterministic `0 < c ≤ C` on one full-measure set. -/
theorem erdos524_theta1 :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      c ≤ liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ≤ C := by
  sorry

/-- Unconditional exact deterministic constant lower envelope for Erdős Problem #524:
there exists a single deterministic `K > 0` such that for Lebesgue-a.e. `t ∈ (0, 1)`,
`liminf_{n → ∞} M_n(t) / elementaryLowerScale n = K`. -/
theorem erdos524_theta1_exact_liminf :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K := by
  sorry

/-- Combined unconditional exact-constant theorem for Erdős Problem #524: there exists
a single deterministic `K > 0` such that on one full-measure subset of `(0, 1)`, the
Salem–Zygmund upper envelope equals `1` and the normalized lower envelope equals `K`. -/
theorem erdos524_exactConstant :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K := by
  sorry

/-- Unconditional two-sided raw threshold characterization of the lower envelope
of Erdős Problem #524 for Lebesgue-a.e. `t ∈ (0, 1)`. -/
theorem erdos524_lowerEnvelope_bounds :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      (∀ a : ℝ, envelopeCritical < a → ∀ᶠ n in atTop,
        envelopeThreshold a n ≤ polyMax (coefficients (binaryCode t)) n) ∧
      (∀ a : ℝ, 0 < a → a < envelopeCritical → ∃ᶠ n in atTop,
        polyMax (coefficients (binaryCode t)) n ≤ envelopeThreshold a n) := by
  sorry

/-- Unconditional sharp logarithmic lower envelope for Erdős Problem #524:
`liminf_{n → ∞} log (M_n(t) / √n) / (log log n)^{1/3} = -(3 π² / 4)^{1/3}` a.e. -/
theorem erdos524_lowerEnvelope :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      liminf (fun n => Real.log (polyMax (coefficients (binaryCode t)) n / Real.sqrt n) /
        (Real.log (Real.log n)) ^ ((1 : ℝ) / 3)) atTop =
          -((3 * Real.pi ^ 2 / 4) ^ ((1 : ℝ) / 3)) := by
  sorry

/-- Combined unconditional Erdős Problem #524 theorem: sharp Salem–Zygmund upper envelope
and sharp logarithmic lower envelope simultaneously a.e. on `(0, 1)`. -/
theorem erdos524 :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => Real.log (polyMax (coefficients (binaryCode t)) n / Real.sqrt n) /
        (Real.log (Real.log n)) ^ ((1 : ℝ) / 3)) atTop =
          -((3 * Real.pi ^ 2 / 4) ^ ((1 : ℝ) / 3)) := by
  sorry

end Erdos.Problem524
