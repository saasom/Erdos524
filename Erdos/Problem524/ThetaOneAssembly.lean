module

public import Erdos.Problem524.ThetaOneDense
public import Erdos.Problem524.ThetaOneSparse
public import Erdos.Problem524.WalkLIL

/-!
# Erdos/Problem524/ThetaOneAssembly.lean
-/

@[expose] public section

open MeasureTheory Filter Set Erdos.Problem1144

namespace Erdos.Problem524

/-- The elementary critical scale is eventually a lower bound up to one
positive constant, and frequently an upper bound up to another. -/
theorem erdos524_theta1_bounds_of_smallBall (h : FiniteGaussSmallBallThetaOne) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      (∀ᶠ n in atTop, c * elementaryLowerScale n ≤ polyMax (coefficients (binaryCode t)) n) ∧
      (∃ᶠ n in atTop, polyMax (coefficients (binaryCode t)) n ≤ C * elementaryLowerScale n) := by
  obtain ⟨lo, hi, γ, hlo, hlt, hγ, law⟩ := thetaOne_two_multipliers h
  have hhi := hlo.trans hlt
  have hd := ae_eventually_polyMax_ge_of_dyadic_sum _
    (thetaOne_dense hlo hγ (law.mono fun _ hn => hn.1))
  have hs := thetaOne_sparse hhi hγ (law.mono fun _ hn => hn.2)
  refine ⟨lo / 3, 1 + hi * Real.exp envelopeCritical, by positivity, ?_,
    measurePreserving_binaryCode.quasiMeasurePreserving.ae (hd.and hs)⟩
  have H := Real.one_le_exp envelopeCritical_pos.le
  linarith only [mul_le_mul_of_nonneg_left H hhi.le, hlo, hlt]

private lemma elementary_liminf {f : ℕ → ℝ} {c C : ℝ}
    (lo : ∀ᶠ n in atTop, c * elementaryLowerScale n ≤ f n)
    (hi : ∃ᶠ n in atTop, f n ≤ C * elementaryLowerScale n) :
    c ≤ liminf (fun n => f n / elementaryLowerScale n) atTop ∧
      liminf (fun n => f n / elementaryLowerScale n) atTop ≤ C := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < elementaryLowerScale n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold elementaryLowerScale envelopeThreshold
    positivity
  have hl := (lo.and hp).mono fun n hn => (le_div_iff₀ hn.2).2 hn.1
  have hu := (hi.and_eventually hp).mono fun n hn => (div_le_iff₀ hn.2).2 hn.1
  exact ⟨le_liminf_of_le (.of_frequently_le hu) hl,
    liminf_le_of_frequently_le hu (isBoundedUnder_of_eventually_ge hl)⟩

/-- Positive finite deterministic bounds on the elementary normalized liminf. -/
theorem erdos524_theta1_liminf_of_smallBall (h : FiniteGaussSmallBallThetaOne) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      c ≤ liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ≤ C := by
  obtain ⟨c, C, hc, hC, H⟩ := erdos524_theta1_bounds_of_smallBall h
  exact ⟨c, C, hc, hC, H.mono fun _ ht => elementary_liminf ht.1 ht.2⟩

/-- Both envelopes on the same full Lebesgue measure subset of the unit interval. -/
theorem erdos524_theta1_of_smallBall (h : FiniteGaussSmallBallThetaOne) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      c ≤ liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop ≤ C := by
  obtain ⟨c, C, hc, hC, H⟩ := erdos524_theta1_liminf_of_smallBall h
  exact ⟨c, C, hc, hC, erdos524_upperEnvelope.and H⟩

end Erdos.Problem524
