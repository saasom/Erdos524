module

public import Erdos.Problem524.LowerEnvelopeScale
public import Erdos.Problem524.TwoEndpointTransfer

/-!
# Erdos/Problem524/LowerEnvelopeComparison.lean
-/

@[expose] public section

open Filter MeasureTheory Erdos.Problem1144

namespace Erdos.Problem524

/-- Single-degree comparison at fixed radius multipliers. The error is
`exp (-log n / 2)`. All endpoint probabilities use the shared finite-degree law. -/
def TwoEndpointComparison : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∀ᶠ n : ℕ in atTop,
    let r := c * Real.exp (-a * envelopeScale n)
    let p := mu.real {w | polyMax (coefficients w) n ≤ c * envelopeThreshold a n}
    let e := Real.exp (-(1/2:ℝ) * Real.log n)
    finiteGaussSmallBall (n/2) ((1/2)*r)^2 - e ≤ p ∧
      p ≤ finiteGaussSmallBall (n/2) (2*r)^2 + e

/-- One-degree sign probabilities with separated logarithmic exponents. -/
def SignSmallBallLogBounds : Prop :=
  ∀ a c δ : ℝ, 0 < a → 0 < c → 0 < δ → ∀ᶠ n : ℕ in atTop,
    let p := mu.real {w | polyMax (coefficients w) n ≤ c * envelopeThreshold a n}
    (Real.log n)^(-(envelopeExponent a + δ)) ≤ p ∧ p ≤ (Real.log n)^(-(envelopeExponent a - δ))

private theorem absorb_error (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-(1/2:ℝ)*x) ≤ (1/2:ℝ) * x^b := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : 0 < (1/2:ℝ)) b).bound
    (by norm_num : 0 < (1/2:ℝ))
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with x hx hp
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hp _)] using hx

theorem signSmallBallLogBounds_of_comparison (hSB : FiniteGaussSmallBallAsymptotic)
    (ht : TwoEndpointComparison) : SignSmallBallLogBounds := by
  intro a c δ ha hc hδ
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let B := envelopeExponent a
  have hd : 0 < δ/2 := half_pos hδ
  have hscale := ((tendsto_rpow_atTop hd).comp hl).eventually_ge_atTop 2
  filter_upwards [ht a c ha hc, finiteGaussSmallBall_sq_log_bounds hSB ha
    (mul_pos (by norm_num : 0 < (1/2:ℝ)) hc) hd, finiteGaussSmallBall_sq_log_bounds hSB
    ha (mul_pos (by norm_num : (0:ℝ) < 2) hc) hd, hscale,
    hl.eventually (absorb_error (-(B+δ/2))), hl.eventually (absorb_error (-(B-δ/2))),
    hl.eventually_gt_atTop 0] with n h hlow hupp hs hel heu hp
  dsimp only at h ⊢
  simp only [mul_assoc] at hlow hupp
  have hdouble (q : ℝ) : 2*(Real.log n)^q ≤ (Real.log n)^(q+δ/2) := by
    rw [Real.rpow_add hp, mul_comm]
    gcongr
    exact hs
  have l := hdouble (-(B+δ))
  have u := hdouble (-(B-δ/2))
  rw [show -(B+δ)+δ/2 = -(B+δ/2) by ring] at l
  rw [show -(B-δ/2)+δ/2 = -(B-δ) by ring] at u
  dsimp [B] at l u hel heu
  constructor <;> linarith [hlow.1, hupp.2, h.1, h.2]

end Erdos.Problem524
