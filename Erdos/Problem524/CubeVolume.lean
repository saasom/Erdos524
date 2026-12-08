module

public import Erdos.Problem524.IndependentModeLower
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Erdos/Problem524/CubeVolume.lean
-/

@[expose] public section

open MeasureTheory Set Real Finset
open scoped ENNReal Function

namespace Erdos.Problem524

/-- Volume estimate at the enlarged radius. On the ball the product Gaussian
kernel with variance nine is at least exp(-k/2). -/
theorem volume_quadratic_ball (k : ℕ) :
    volume {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ 9 * (k : ℝ)} ≤
      ENNReal.ofReal ((3 * sqrt (2 * π * exp 1)) ^ k) := by
  let f := fun x : ℝ => exp (-(1 / 18 : ℝ) * x ^ 2)
  let F := fun x : Fin k → ℝ => ∏ i, f (x i)
  have hI : Integrable F := Integrable.fintype_prod (μ := fun _ => volume)
    (fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 18))
  let a := exp (-(k : ℝ) / 2)
  have ha : 0 < a := exp_pos _
  let U := {x : Fin k → ℝ | a ≤ F x}
  have sub : {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ 9 * (k : ℝ)} ⊆ U := by
    intro x hx
    change exp _ ≤ ∏ i, exp _
    rw [← exp_sum, ← mul_sum]
    exact exp_le_exp.mpr (by dsimp at hx; linarith)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := volume) (f := F) (ae_of_all _ fun x => prod_nonneg fun i _ => (exp_pos _).le) hI a
  change a * volume.real U ≤ ∫ x : Fin k → ℝ, ∏ i : Fin k, f (x i) at hmark
  rw [integral_fintype_prod_volume_eq_pow, Fintype.card_fin,
    show (∫ x, f x) = _ from integral_gaussian (1 / 18)] at hmark
  have hs : sqrt (π / (1 / 18)) = 3 * sqrt (2 * π) := by
    rw [show π / (1 / 18) = 3 ^ 2 * (2 * π) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have he : exp ((k : ℝ) / 2) = (sqrt (exp 1)) ^ k := by
    rw [← Real.exp_half, ← exp_nat_mul]
    congr 1
    ring
  have bound : volume.real U ≤ (3 * sqrt (2 * π * exp 1)) ^ k := by
    rw [hs] at hmark
    rw [sqrt_mul (by positivity), ← mul_assoc, mul_pow, ← he]
    have ha' : exp ((k : ℝ) / 2) * a = 1 := by
      rw [show a = exp (-(k : ℝ) / 2) from rfl, ← exp_add]
      simp only [exp_eq_one_iff]; ring
    nlinarith only [mul_le_mul_of_nonneg_left hmark (exp_pos ((k : ℝ) / 2)).le,
      congrArg (fun t => t * volume.real U) ha']
  apply (measure_mono sub).trans
  have hfin : volume U ≠ ∞ := (hI.measure_ge_lt_top ha).ne
  simpa [Measure.real, ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal bound

end Erdos.Problem524
