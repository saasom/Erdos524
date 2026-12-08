module

public import Erdos.Problem524.WalkLIL
public import Erdos.Problem524.CauchyPotentialUpper
public import Erdos.Problem524.ThetaOneUpper
public import Erdos.Problem524.ThetaOneLower
public import Erdos.Problem524.ThetaOneAssembly
public import Erdos.Problem524.ExactConstant

/-!
# Erdos/Problem524/Final.lean
-/

@[expose] public section

open MeasureTheory Filter Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Unconditional two-sided `O(L^2)`-precision finite-degree Gaussian small-ball
estimate, assembled from the uniform Cauchy determinant upper bound, the moving
quantile-grid upper bound, and the independent-copy cube-collision lower bound. -/
theorem finiteGaussSmallBallThetaOne : FiniteGaussSmallBallThetaOne :=
  ⟨finiteGaussSmallBallThetaOne_upper,
   finiteGaussSmallBallThetaOne_lower_of_cauchyUpper cauchyDetUpper⟩

/-- Unconditional `Θ(1)` constant-factor elementary lower envelope bounds for
Erdős Problem #524: there exist deterministic constants `0 < c ≤ C` such that
for Lebesgue-a.e. `t ∈ (0, 1)`, eventually
`c * elementaryLowerScale n ≤ M_n(t)` and frequently
`M_n(t) ≤ C * elementaryLowerScale n`, where
`elementaryLowerScale n = √n * exp (-(3 π² / 4)^(1/3) * (log log n)^(1/3))`. -/
theorem erdos524_theta1_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      (∀ᶠ n in atTop, c * elementaryLowerScale n ≤ polyMax (coefficients (binaryCode t)) n) ∧
      (∃ᶠ n in atTop, polyMax (coefficients (binaryCode t)) n ≤ C * elementaryLowerScale n) :=
  erdos524_theta1_bounds_of_smallBall finiteGaussSmallBallThetaOne

/-- Unconditional `Θ(1)` constant-factor liminf theorem for Erdős Problem #524:
there exist deterministic constants `0 < c ≤ C` such that for Lebesgue-a.e.
`t ∈ (0, 1)`, `c ≤ liminf_{n → ∞} M_n(t) / elementaryLowerScale n ≤ C`. -/
theorem erdos524_theta1_liminf :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      c ≤ liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ≤ C :=
  erdos524_theta1_liminf_of_smallBall finiteGaussSmallBallThetaOne

/-- Combined unconditional Erdős Problem #524 `Θ(1)` theorem: on a single full
Lebesgue-measure subset of `(0, 1)`, the Salem–Zygmund upper envelope holds with
exact constant `1` and the elementary lower envelope holds up to deterministic
positive multiplicative constants `0 < c ≤ C`. -/
theorem erdos524_theta1 :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      c ≤ liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ≤ C :=
  erdos524_theta1_of_smallBall finiteGaussSmallBallThetaOne

/-- Unconditional exact deterministic constant lower envelope for Erdős Problem #524:
by Kolmogorov's 0–1 law applied to the tail-invariant normalized `liminf`, there exists
a single deterministic constant `0 < K < ∞` such that for Lebesgue-a.e. `t ∈ (0, 1)`,
`liminf_{n → ∞} M_n(t) / elementaryLowerScale n = K`. -/
theorem erdos524_theta1_exact_liminf :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K :=
  erdos524_theta1_exact_liminf_of_smallBall finiteGaussSmallBallThetaOne

/-- Combined unconditional exact-constant theorem for Erdős Problem #524: there exists
a single deterministic constant `0 < K < ∞` such that on one full Lebesgue-measure subset
of `(0, 1)`, the Salem–Zygmund upper envelope equals `1` and the normalized lower envelope
equals `K`. -/
theorem erdos524_exactConstant :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K :=
  erdos524_exactConstant_of_smallBall finiteGaussSmallBallThetaOne

/-- Unconditional two-sided raw threshold characterization of the lower envelope
of Erdős Problem #524 for Lebesgue-a.e. `t ∈ (0, 1)`, deduced directly from
`erdos524_theta1_bounds`. -/
theorem erdos524_lowerEnvelope_bounds :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      (∀ a : ℝ, envelopeCritical < a → ∀ᶠ n in atTop,
        envelopeThreshold a n ≤ polyMax (coefficients (binaryCode t)) n) ∧
      (∀ a : ℝ, 0 < a → a < envelopeCritical → ∃ᶠ n in atTop,
        polyMax (coefficients (binaryCode t)) n ≤ envelopeThreshold a n) := by
  obtain ⟨c, C, hc, hcC, H⟩ := erdos524_theta1_bounds
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  filter_upwards [H] with t ⟨hlo, hhi⟩
  refine ⟨fun a ha => ?_, fun a _ ha => ?_⟩
  · have hgrow := (envelopeScale_grows.const_mul_atTop (sub_pos.mpr ha)).eventually_ge_atTop
      (-Real.log c)
    filter_upwards [hlo, hgrow] with n hn hsc
    have hexp :
        Real.exp (-a * envelopeScale n) ≤ c * Real.exp (-envelopeCritical * envelopeScale n) := by
      have h1 : Real.log c + (-envelopeCritical * envelopeScale n) ≥ -a * envelopeScale n := by
        linarith
      calc
        Real.exp (-a * envelopeScale n)
            ≤ Real.exp (Real.log c + (-envelopeCritical * envelopeScale n)) :=
              Real.exp_le_exp.mpr h1
        _ = c * Real.exp (-envelopeCritical * envelopeScale n) := by
              rw [Real.exp_add, Real.exp_log hc]
    have hthr : envelopeThreshold a n ≤ c * elementaryLowerScale n := by
      unfold elementaryLowerScale envelopeThreshold
      calc
        Real.sqrt n * Real.exp (-a * envelopeScale n)
            ≤ Real.sqrt n * (c * Real.exp (-envelopeCritical * envelopeScale n)) :=
              mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
        _ = c * (Real.sqrt n * Real.exp (-envelopeCritical * envelopeScale n)) := by ring
    exact hthr.trans hn
  · have hgrow := (envelopeScale_grows.const_mul_atTop (sub_pos.mpr ha)).eventually_ge_atTop
      (Real.log C)
    apply (hhi.and_eventually hgrow).mono
    rintro n ⟨hn, hsc⟩
    have hexp : C * Real.exp (-envelopeCritical * envelopeScale n) ≤
        Real.exp (-a * envelopeScale n) := by
      have h1 : Real.log C + (-envelopeCritical * envelopeScale n) ≤ -a * envelopeScale n := by
        linarith
      calc
        C * Real.exp (-envelopeCritical * envelopeScale n)
            = Real.exp (Real.log C + (-envelopeCritical * envelopeScale n)) := by
              rw [Real.exp_add, Real.exp_log hC]
        _ ≤ Real.exp (-a * envelopeScale n) := Real.exp_le_exp.mpr h1
    have hthr : C * elementaryLowerScale n ≤ envelopeThreshold a n := by
      unfold elementaryLowerScale envelopeThreshold
      calc
        C * (Real.sqrt n * Real.exp (-envelopeCritical * envelopeScale n))
            = Real.sqrt n * (C * Real.exp (-envelopeCritical * envelopeScale n)) := by ring
        _ ≤ Real.sqrt n * Real.exp (-a * envelopeScale n) :=
              mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
    exact hn.trans hthr

/-- Unconditional sharp logarithmic lower envelope for Erdős Problem #524:
for Lebesgue-a.e. `t ∈ (0, 1)`,
`liminf_{n → ∞} log (M_n(t) / √n) / (log log n)^(1/3) = -(3 π² / 4)^(1/3)`,
deduced directly from `erdos524_lowerEnvelope_bounds`. -/
theorem erdos524_lowerEnvelope :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      liminf (fun n => Real.log (polyMax (coefficients (binaryCode t)) n / Real.sqrt n) /
        (Real.log (Real.log n)) ^ ((1 : ℝ) / 3)) atTop =
          -((3 * Real.pi ^ 2 / 4) ^ ((1 : ℝ) / 3)) := by
  filter_upwards [erdos524_lowerEnvelope_bounds] with t h
  let M := fun n => polyMax (coefficients (binaryCode t)) n
  let f := fun n => Real.log (M n / Real.sqrt n) / envelopeScale n
  have hs : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have lo (a : ℝ) (ha : envelopeCritical < a) : ∀ᶠ n in atTop, -a ≤ f n := by
    filter_upwards [h.1 a ha, hs, envelopeScale_grows.eventually_gt_atTop 0] with n hn hp ht
    have he : Real.exp (-a * envelopeScale n) ≤ M n / Real.sqrt n :=
      (le_div_iff₀ hp).2 (by simpa only [mul_comm, envelopeThreshold, M] using hn)
    exact (le_div_iff₀ ht).2 ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).2 he)
  have pos : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [h.1 (envelopeCritical + 1) (by linarith), hs] with n hn hp
    exact (mul_pos hp (Real.exp_pos _)).trans_le hn
  have hi (a : ℝ) (ha : 0 < a) (hac : a < envelopeCritical) : ∃ᶠ n in atTop, f n ≤ -a := by
    apply ((h.2 a ha hac).and_eventually ((pos.and hs).and
      (envelopeScale_grows.eventually_gt_atTop 0))).mono
    rintro n ⟨hn, ⟨hm, hp⟩, ht⟩
    apply (div_le_iff₀ ht).2
    apply (Real.log_le_iff_le_exp (div_pos hm hp)).2
    exact (div_le_iff₀ hp).2 (by simpa only [mul_comm, envelopeThreshold, M] using hn)
  change liminf f atTop = -envelopeCritical
  apply le_antisymm
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨a, ha, hac⟩ := exists_between (show max 0 (-c) < envelopeCritical from
      max_lt envelopeCritical_pos (by linarith))
    exact (liminf_le_of_frequently_le (hi a (lt_of_le_of_lt (le_max_left ..) ha) hac)
      (isBoundedUnder_of_eventually_ge (lo (envelopeCritical + 1) (by linarith)))).trans_lt
        (by linarith [lt_of_le_of_lt (le_max_right ..) ha])
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨a, ha, hac⟩ := exists_between (show envelopeCritical < -c by linarith)
    apply lt_of_lt_of_le (by linarith : c < -a)
    apply le_liminf_of_le _ (lo a ha)
    exact .of_frequently_le (hi (envelopeCritical / 2) (half_pos envelopeCritical_pos)
      (half_lt_self envelopeCritical_pos))

/-- Combined unconditional Erdős Problem #524 theorem: both the sharp upper envelope
(Salem–Zygmund) and the sharp logarithmic lower envelope hold simultaneously on a
full-measure set of `t ∈ (0, 1)`. -/
theorem erdos524 :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => Real.log (polyMax (coefficients (binaryCode t)) n / Real.sqrt n) /
        (Real.log (Real.log n)) ^ ((1 : ℝ) / 3)) atTop =
          -((3 * Real.pi ^ 2 / 4) ^ ((1 : ℝ) / 3)) := by
  filter_upwards [erdos524_upperEnvelope, erdos524_lowerEnvelope] with t hu hl
  exact ⟨hu, hl⟩

end Erdos.Problem524
