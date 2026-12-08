module

public import Erdos.Problem524.ChartCollision
public import Erdos.Problem524.ThetaOneParameters

/-!
# Erdos/Problem524/ThetaOneLower.lean
-/

@[expose] public section

open Matrix Real Filter

namespace Erdos.Problem524

private noncomputable def cubeFactor := 3 * sqrt (2 * π * exp 1)

private noncomputable def quadraticCost (C U V : ℝ) :=
  let h := log 48
  4 + (U + V) * cubeFactor + (3 * U + 9 * C + 9 * V) / 2 +
    (12 * h + 6 * h ^ 2 + h ^ 3) / (12 * π ^ 2)

private lemma cost_bound {L u C U V : ℝ} {m d : ℕ} (hL : 1 ≤ L) (hC : 0 < C)
    (hV : 0 < V) (hm : (m : ℝ) ≤ U * L ^ 2) (hd : (d : ℝ) ≤ V * L)
    (hu₀ : 2 ≤ u) (hu : u ≤ 3 * L) (hlog : u + log u ≤ 2 * L + log 48) :
    4 * cubeFactor ^ (m + d) *
      sqrt (exp (3 * m + ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2)) *
        (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d) ≤
      exp ((2 / (3 * π ^ 2)) * L ^ 3 + quadraticCost C U V * L ^ 2) := by
  let h := log 48
  have hh : 0 ≤ h := log_nonneg (by norm_num)
  have hL' : 0 ≤ L := by linarith
  have hL₂ : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL' (sub_nonneg.mpr hL)]
  have hF : 0 ≤ cubeFactor := by unfold cubeFactor; positivity
  have hpc : cubeFactor ^ (m + d) ≤ exp (((m : ℝ) + d) * cubeFactor) := by
    rw [← Nat.cast_add, exp_nat_mul]
    exact pow_le_pow_left₀ hF (by linarith [add_one_le_exp cubeFactor]) _
  have hshort : 1 + (exp (-2 * L) / 2)⁻¹ ^ 2 ≤ exp (5 + 4 * L) := by
    rw [inv_div, div_pow, ← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
    push_cast
    ring_nf
    rw [exp_add]
    nlinarith [one_le_exp (show 0 ≤ L * 4 by positivity), add_one_le_exp 5,
      mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ exp 5 by linarith [add_one_le_exp 5])
        (exp_pos (L * 4)).le]
  have hs : (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d ≤ exp (d * (5 + 4 * L)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hshort _
  let E := 3 * m + ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2)
  have hr : sqrt (exp E * (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d) ≤
      exp ((E + d * (5 + 4 * L)) / 2) := by
    rw [exp_half, exp_add E _]
    gcongr
  have hcost : 4 * cubeFactor ^ (m + d) * sqrt (exp E * (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d) ≤
      exp (4 + ((m : ℝ) + d) * cubeFactor + (E + d * (5 + 4 * L)) / 2) := by
    rw [exp_add (4 + _) _, exp_add 4 _]
    gcongr
    linarith [add_one_le_exp 4]
  apply hcost.trans (exp_le_exp.mpr ?_)
  have hcubic : (u + log u) ^ 3 ≤ 8 * L ^ 3 + (12 * h + 6 * h ^ 2 + h ^ 3) * L ^ 2 := by
    apply (pow_le_pow_left₀ (add_nonneg (by linarith) (log_nonneg (by linarith))) hlog 3).trans
    change (2 * L + h) ^ 3 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ 6 * h ^ 2),
      mul_le_mul_of_nonneg_left (hL.trans hL₂) (by positivity : 0 ≤ h ^ 3)]
  have hc := div_le_div_of_nonneg_right hcubic (by positivity : 0 ≤ 6 * π ^ 2)
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ u) hu 2) hC.le
  have hd' := mul_le_mul_of_nonneg_left hL₂ hV.le
  have hdim := mul_le_mul_of_nonneg_right (add_le_add hm (hd.trans hd')) hF
  have hsd := mul_le_mul hd (show 5 + 4 * L ≤ 9 * L by linarith) (by positivity) (by positivity)
  dsimp only [E, quadraticCost]
  change _ ≤ _ + (4 + (U + V) * cubeFactor + (3 * U + 9 * C + 9 * V) / 2 +
    (12 * h + 6 * h ^ 2 + h ^ 3) / (12 * π ^ 2)) * L ^ 2
  simp only [div_eq_mul_inv, _root_.mul_inv_rev] at hc ⊢
  norm_num at hc ⊢
  linarith only [hc, hsq, hdim, hsd, hm, hL.trans hL₂]

/-- Finite-degree lower bound at quadratic precision from the uniform Cauchy
minor estimate. Both charts are tested on the same rotated coefficient vector. -/
theorem finiteGaussSmallBallThetaOne_lower_of_cauchyUpper (hDet : CauchyDetUpper) :
    ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
      ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * exp (4 * L) ≤ (n : ℝ) →
        exp (-(2 / (3 * π ^ 2)) * L ^ 3 - K * L ^ 2) ≤ finiteGaussSmallBall n (exp (-L)) := by
  obtain ⟨C, u₀, hC, hu₀, H⟩ := hDet.regularized
  obtain ⟨U, V, hU, hV, hp⟩ := thetaOne_chart_parameters u₀
  obtain ⟨Lmin, hp⟩ := eventually_atTop.mp hp
  let K := quadraticCost C U V
  have hK : 0 < K := by
    dsimp [K, quadraticCost, cubeFactor]
    positivity [log_pos (by norm_num : (1 : ℝ) < 48)]
  refine ⟨K, max 2 Lmin, 32 * U, hK, le_max_left .., by positivity, ?_⟩
  intro n L hL hn
  have hL₁ : 1 ≤ L := by linarith [(le_max_left 2 Lmin).trans hL]
  have hLp : 0 < L := by linarith
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  obtain ⟨b, M, d, d₀, u, hd, hM, hm, h₀, hs, hl, ht, hue, hu, hup, hu₃, hlog⟩ :=
    hp L ((le_max_right ..).trans hL)
  let m := b * (M + 1)
  let t : Fin m → ℝ := meshTime
  let δ := exp (-L)
  let r := sqrt L * δ
  let a := exp (-2 * L) / 2
  let E := (u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2
  have hr : 0 < r := by dsimp [r, δ]; positivity
  have hscale : 16 / r ^ 2 * L = 16 * exp (2 * L) := by
    dsimp [r, δ]
    rw [mul_pow, sq_sqrt hLp.le, ← exp_nat_mul]
    push_cast
    rw [show 2 * (-L) = -(2 * L) by ring, exp_neg]
    field_simp
  have hsmall : (m : ℝ) * ((16 / r ^ 2) * L / n) ≤ 1 / 2 := by
    rw [hscale, ← mul_div_assoc, div_le_iff₀ hn']
    have hL₆ : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL₁ (by norm_num)
    have he := exp_le_exp.mpr (show 2 * L ≤ 4 * L by linarith)
    have h' := mul_le_mul (hm.trans (mul_le_mul_of_nonneg_left hL₆ hU.le)) he
      (exp_pos _).le (by positivity)
    change _ ≤ (n : ℝ) at hn
    change (m : ℝ) * (16 * exp (2 * L)) ≤ _
    change (m : ℝ) * exp (2 * L) ≤ _ at h'
    linarith only [hn, h']
  have hdet : (1 + (16 / r ^ 2 * L) • finiteGaussCov n (fun i => L * exp (t i))).det ≤
      exp (3 * m + E) := by
    apply (finite_longMesh_det_le (by exact_mod_cast hn') t hLp (by positivity) hsmall).trans
    have hc := H u hu m t (fun i => meshTime_nonneg i)
    change exp u = 16 / r ^ 2 at hue
    rw [← hue]
    calc
      _ ≤ (3 / 2 : ℝ) ^ m * (2 ^ m * exp E) := by gcongr
      _ = (3 : ℝ) ^ m * exp E := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ exp (3 * m + E) := by
        rw [exp_add (3 * m) E, mul_comm (3 : ℝ), exp_nat_mul]
        gcongr
        linarith [add_one_le_exp 3]
  have ha : exp L * a ≤ δ / 2 := by
    dsimp [a, δ]
    rw [← mul_div_assoc, ← exp_add, show L + -2 * L = -L by ring]
  have hit := finite_chart_collision_cost (by exact_mod_cast hn') hd hM hLp (exp_pos (-L))
    (a := a) (by dsimp [a]; positivity) ha hs hl ht hdet
  have hc := cost_bound hL₁ hC hV hm h₀ (hu₀.trans hu) hu₃ hlog
  have hprob : 0 ≤ finiteGaussSmallBall n δ := ENNReal.toReal_nonneg
  have hh := hit.trans (mul_le_mul_of_nonneg_right hc hprob)
  rw [show -(2 / (3 * π ^ 2)) * L ^ 3 - K * L ^ 2 =
    -((2 / (3 * π ^ 2)) * L ^ 3 + K * L ^ 2) by ring, exp_neg]
  exact (inv_le_iff_one_le_mul₀' (exp_pos _)).mpr hh

end Erdos.Problem524
