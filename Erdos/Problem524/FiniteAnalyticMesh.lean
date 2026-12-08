module

public import Erdos.Problem524.GaussianRowBudget
public import Erdos.Problem524.GaussianProfileTail
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Erdos/Problem524/FiniteAnalyticMesh.lean
-/

@[expose] public section

open MeasureTheory Set Finset Real WithLp Metric Matrix

open scoped NNReal

namespace Erdos.Problem524

/-- Entire complex feature of the rescaled finite-degree profile. -/
noncomputable def longFeature (n : ℕ) (L : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 fun k => ((sqrt L / sqrt n : ℝ) : ℂ) *
    Complex.exp (-((((k : ℝ) + 1) * L / n : ℝ) : ℂ) * Complex.exp z)

theorem longFeature_entire (n : ℕ) (L : ℝ) : Differentiable ℂ (longFeature n L) := by
  apply (differentiable_piLp _).mpr
  intro i
  dsimp [longFeature]
  fun_prop

private lemma cos_one_pos : 0 < cos 1 :=
  cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_gt_three])

/-- The uniform constant in the Cauchy coefficient bound. -/
noncomputable def longFeatureConstant := sqrt (exp 1 / (2 * cos 1))

theorem norm_longFeature_circle {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (c : ℝ)
    {z : ℂ} (hz : z ∈ sphere (c : ℂ) 1) :
    ‖longFeature n L z‖ ≤ longFeatureConstant * exp (-c / 2) := by
  have hnorm := mem_sphere_iff_norm.mp hz
  have hre := Complex.abs_re_le_norm (z - (c : ℂ))
  have him := Complex.abs_im_le_norm (z - (c : ℂ))
  simp only [hnorm, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hre him
  have hcos : cos 1 ≤ cos z.im := by
    rw [← cos_abs z.im]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three]) him
  let w := (Complex.exp z).re
  have hw : exp (c - 1) * cos 1 ≤ w := by
    rw [show w = _ from Complex.exp_re z]
    exact mul_le_mul (exp_le_exp.mpr (by linarith [(abs_le.mp hre).1]))
      hcos cos_one_pos.le (exp_pos _).le
  have hwpos : 0 < w := (mul_pos (exp_pos _) cos_one_pos).trans_le hw
  have hrow (k : Fin n) : ‖longFeature n L z k‖ =
      sqrt L * profileWeight (fun _ => 1) n (L * w) k := by
    simp only [longFeature, ofLp_toLp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ sqrt L / sqrt n), Complex.norm_exp, neg_mul,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      profileWeight, one_mul]
    dsimp [w]
    ring_nf
  have hs := profile_energy (fun _ => 1) (fun _ => by norm_num) hn (T := L * w) n
  rw [← Fin.sum_univ_eq_sum_range] at hs
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hrow, mul_pow, sq_sqrt hL.le]
  rw [← mul_sum, sq_sqrt (by positivity [cos_one_pos]),
    ← exp_nat_mul]
  push_cast
  have hb : L * (∑ i : Fin n, profileWeight (fun _ => 1) n (L * w) i ^ 2) ≤ 1 / (2 * w) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hs]
  apply hb.trans
  rw [show (2 : ℝ) * (-c / 2) = -c by ring, div_mul_eq_mul_div, ← exp_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity [cos_one_pos])).mpr
  have hg := mul_le_mul_of_nonneg_left hw (exp_pos (1 - c)).le
  rw [← mul_assoc, ← exp_add, show 1 - c + (c - 1) = 0 by ring, exp_zero, one_mul] at hg
  convert (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2)) using 1 <;>
    ring_nf

/-- Real Taylor coefficient rows. Taking real parts commutes with the finite
observation sum. -/
noncomputable def longTaylorRow (n : ℕ) (L c : ℝ) (m : ℕ) : Fin n → ℝ := fun k =>
  (((cauchyPowerSeries (longFeature n L) c 1).coeff m) k).re

theorem longTaylorRow_energy {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (c : ℝ) (m : ℕ) :
    sqrt (∑ k, longTaylorRow n L c m k ^ 2) ≤ longFeatureConstant * exp (-c / 2) := by
  let F := longFeature n L
  let p := cauchyPowerSeries F c 1
  let C := longFeatureConstant * exp (-c / 2)
  have hnorm : sqrt (∑ k, longTaylorRow n L c m k ^ 2) ≤ ‖p.coeff m‖ := by
    apply sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_le_sum
    intro k _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  apply hnorm.trans
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hh := norm_cauchyPowerSeries_le F c 1 m
  simp only [abs_one, inv_one, one_pow, mul_one] at hh
  apply hh.trans
  have hI := intervalIntegral.integral_mono_on (μ := volume) (by positivity : 0 ≤ 2 * π)
    (((longFeature_entire n L).continuous.comp (continuous_circleMap c 1)).norm.intervalIntegrable
      _ _)
    (g := fun _ => C) intervalIntegrable_const
    (fun x _ => norm_longFeature_circle hn hL c (circleMap_mem_sphere _ (by norm_num) x))
  rw [intervalIntegral.integral_const] at hI
  apply (mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ (2 * π)⁻¹)).trans_eq
  simp only [sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : 2 * π ≠ 0), one_mul]
  rfl

/-- The real row series synthesizes the original finite Gaussian profile
at every real displacement from the expansion centre. -/
theorem longTaylorRow_hasSum (n : ℕ) (L c u : ℝ) (g : Fin n → ℝ) :
    HasSum (fun m => u ^ m * (longTaylorRow n L c m ⬝ᵥ g))
      (sqrt L * finiteGaussPoly n g (L * exp (c + u))) := by
  let F := longFeature n L
  let p := cauchyPowerSeries F c 1
  have h := ((longFeature_entire n L).hasFPowerSeriesOnBall (c : ℂ)
    (by norm_num : (0 : ℝ≥0) < 1)).hasSum (y := (u : ℂ)) (by simp)
  have hk (k : Fin n) : HasSum (fun m => u ^ m * longTaylorRow n L c m k)
      ((F ((c : ℂ) + u) k).re) := by
    have he := Complex.hasSum_re (h.mapL (EuclideanSpace.proj k))
    simp only [NNReal.coe_one, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      prod_const, card_univ, Fintype.card_fin, ← Complex.ofReal_pow, Complex.coe_smul,
      PiLp.proj_apply, PiLp.smul_apply] at he
    convert he using 1
    funext m
    change _ = ((↑(u ^ m) : ℂ) * _).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have H := hasSum_sum (s := univ) fun (k : Fin n) _ => (hk k).mul_right (g k)
  convert H using 1
  · funext m
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  · simp only [F, longFeature, ofLp_toLp, ← Complex.ofReal_add, ← Complex.ofReal_exp,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, finiteGaussPoly, mul_sum]
    apply sum_congr rfl
    intro k _
    ring_nf

end Erdos.Problem524
