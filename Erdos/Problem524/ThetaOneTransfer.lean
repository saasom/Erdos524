module

public import Erdos.Problem524.SingleDegreeTransfer
public import Erdos.Problem524.ThetaOneInterface

/-!
# Erdos/Problem524/ThetaOneTransfer.lean
-/

@[expose] public section

open MeasureTheory Filter Set Erdos.Problem1144

namespace Erdos.Problem524

/-- The elementary critical scale for the constant-factor lower envelope. -/
noncomputable def elementaryLowerScale (n : ℕ) : ℝ := envelopeThreshold envelopeCritical n

private lemma quadratic_eventually {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ a*x^2+b*x+c := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((|b|+|c|)/a)]
    with x hx h
  have h' := (div_le_iff₀ ha).mp h
  nlinarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_right (neg_abs_le b) (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_left hx (abs_nonneg c), neg_abs_le c]

set_option maxHeartbeats 0 in
-- Both Gaussian expansions and the comparison error are normalized in this proof.
/-- Fixed multipliers on opposite sides of the critical radius buy a quadratic
gain of either sign, even after the relative comparison and its additive error. -/
theorem thetaOne_two_multipliers (h : FiniteGaussSmallBallThetaOne) :
    ∃ lo hi γ : ℝ, 0 < lo ∧ lo < hi ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      let x := envelopeCritical * envelopeScale n
      mu.real {w | polyMax (coefficients w) n ≤ lo * elementaryLowerScale n} ≤
        (Real.log n)⁻¹ * Real.exp (-γ*x^2) ∧
      (Real.log n)⁻¹ * Real.exp (γ*x^2) ≤
        mu.real {w | polyMax (coefficients w) n ≤ hi * elementaryLowerScale n} := by
  obtain ⟨K,U,C,hK,_,hC,hu⟩ := h.upper
  obtain ⟨J,V,D,hJ,_,hD,hv⟩ := h.lower
  let a := 2/(3*Real.pi^2)
  have ha : 0 < a := by dsimp [a]; positivity
  let B := (K+J+3)/(3*a) + 3
  have hB : 0 < B := by dsimp [B]; positivity
  have eqB : 3*a*B = K+J+3+9*a := by dsimp [B]; field_simp; ring
  let lo := Real.exp (-B)/(1+1/2:ℝ)
  let hi := Real.exp B/(1-1/2:ℝ)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : 0 < hi := by dsimp [hi]; positivity
  refine ⟨lo,hi,1,hlo,?_,zero_lt_one,?_⟩
  · dsimp [lo,hi]
    norm_num
    linarith only [Real.exp_pos (-B), Real.exp_lt_exp.mpr (by linarith : -B < B)]
  let x := fun n => envelopeCritical * envelopeScale n
  have hx : Tendsto x atTop atTop := envelopeScale_grows.const_mul_atTop envelopeCritical_pos
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have q₁ := hx.eventually (quadratic_eventually (show 0 < 6*a*B-2*K-2 by linarith)
    (6*a*B^2-4*K*B) (2*a*B^3-2*K*B^2))
  have q₂ := hx.eventually (quadratic_eventually (show 0 < 6*a*B-2*J-2 by linarith)
    (-6*a*B^2+4*J*B) (2*a*B^3-2*J*B^2))
  have error := ((Real.tendsto_exp_div_pow_atTop 1).comp (Real.tendsto_log_atTop.comp hlog)
    ).eventually_ge_atTop (2+2/a)
  filter_upwards [q₁,q₂,error,hx.eventually_ge_atTop (max (U-B) (V+B)),
    hx.eventually_ge_atTop 1, hlog.eventually_gt_atTop 1,
    halfDegree_budget 6 envelopeCritical (-B) C envelopeCritical_pos hC,
    halfDegree_budget 6 envelopeCritical B D envelopeCritical_pos hD,
    twoEndpointComparison_relative envelopeCritical_pos hlo (ρ := 1/2) (by norm_num) (by norm_num),
    twoEndpointComparison_relative envelopeCritical_pos hhi (ρ := 1/2) (by norm_num) (by norm_num)]
    with n hq₁ hq₂ he hn hx₁ hl hb₁ hb₂ hc₁ hc₂
  let y := Real.log (Real.log n)
  have hy : 0 < y := Real.log_pos hl
  have hl' : 0 < Real.log n := by linarith
  have cube : 2*a*(x n)^3 = y := by
    dsimp [x,y]
    rw [mul_pow, ← mul_assoc, envelopeScale_cube hy.le]
    have hh := envelopeExponent_critical
    unfold envelopeExponent at hh
    rw [show 2*a*envelopeCritical^3 = 4*envelopeCritical^3/(3*Real.pi^2) by dsimp [a]; ring,
      hh, one_mul]
  change 2+2/a ≤ Real.exp y / y^1 at he
  rw [pow_one, Real.exp_log hl', le_div_iff₀ hy] at he
  have hsq : (x n)^2 ≤ (x n)^3 := by nlinarith [mul_le_mul_of_nonneg_left hx₁ (sq_nonneg (x n))]
  have err : Real.exp (-(1/2:ℝ)*Real.log n) ≤ Real.exp (-y-2*(x n)^2) := by
    apply Real.exp_le_exp.mpr
    have hh : (2/a)*y = 4*(x n)^3 := by rw [← cube]; field_simp; ring
    rw [add_mul, hh] at he
    linarith
  have r₁ : (1+1/2:ℝ)*(lo*Real.exp (-envelopeCritical*envelopeScale n)) =
      Real.exp (-(x n+B)) := by
    rw [show -(x n+B) = -B + (-envelopeCritical*envelopeScale n) by dsimp [x]; ring, Real.exp_add]
    dsimp [lo]; ring
  have r₂ : (1-1/2:ℝ)*(hi*Real.exp (-envelopeCritical*envelopeScale n)) =
      Real.exp (-(x n-B)) := by
    rw [show -(x n-B) = B + (-envelopeCritical*envelopeScale n) by dsimp [x]; ring, Real.exp_add]
    dsimp [hi]; ring
  have u := hu (n/2) (x n+B) (by linarith [le_max_left (U-B) (V+B)]) (by simpa [x] using hb₁)
  have v := hv (n/2) (x n-B) (by linarith [le_max_right (U-B) (V+B)]) hb₂
  have eu := pow_le_pow_left₀ (show 0 ≤ finiteGaussSmallBall _ _ from measureReal_nonneg) u 2
  have ev := pow_le_pow_left₀ (Real.exp_pos _).le v 2
  rw [← Real.exp_nat_mul] at eu ev
  change _ ≤ Real.exp ((2:ℕ)*(-a*(x n+B)^3+K*(x n+B)^2)) at eu
  change Real.exp ((2:ℕ)*(-a*(x n-B)^3-J*(x n-B)^2)) ≤ _ at ev
  push_cast at eu ev
  have upper := eu.trans (Real.exp_le_exp.mpr (show _ ≤ -y-2*(x n)^2 by
    linarith only [cube,hq₁]))
  have lower := (Real.exp_le_exp.mpr (show -y+2*(x n)^2 ≤ _ by
    linarith only [cube,hq₂])).trans ev
  have two : 2 ≤ Real.exp ((x n)^2) := by
    nlinarith only [hx₁, sq_nonneg (x n-1), Real.add_one_le_exp ((x n)^2)]
  have E (z : ℝ) : 2*Real.exp z ≤ Real.exp (z+(x n)^2) := by
    rw [Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_left two (Real.exp_pos _).le
  have inv : (Real.log n)⁻¹ = Real.exp (-y) := by rw [Real.exp_neg, Real.exp_log hl']
  have t₁ := hc₁.2
  have t₂ := hc₂.1
  rw [r₁] at t₁
  rw [r₂] at t₂
  change _ ≤ (Real.log n)⁻¹ * Real.exp (-1*(x n)^2) ∧
    (Real.log n)⁻¹ * Real.exp (1*(x n)^2) ≤ _
  rw [inv, ← Real.exp_add, ← Real.exp_add]
  constructor
  · have hh := E (-y-2*(x n)^2)
    rw [show -y-2*(x n)^2+(x n)^2 = -y + -1*(x n)^2 by ring] at hh
    exact t₁.trans (by linarith only [upper,err,hh])
  · have hh := E (-y+(x n)^2)
    have hsmall := err.trans (Real.exp_le_exp.mpr (show -y-2*(x n)^2 ≤ -y+(x n)^2 by
      linarith only [sq_nonneg (x n)]))
    rw [show -y+(x n)^2+(x n)^2 = -y+2*(x n)^2 by ring] at hh
    simpa only [one_mul] using (show Real.exp (-y+(x n)^2) ≤ _ by
      apply le_trans _ t₂; linarith only [lower,hh,hsmall])

end Erdos.Problem524
