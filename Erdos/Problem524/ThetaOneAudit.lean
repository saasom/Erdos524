module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Erdos.Problem524.LaplaceGram

/-!
# Erdos/Problem524/ThetaOneAudit.lean
-/

@[expose] public section

namespace Erdos.Problem524

open MeasureTheory Set
open scoped Function

/-- Logarithmic energy of the scaled Cauchy covariance. Each earlier node
appears once at its later pivot, with coefficient two. -/
theorem cauchy_log_energy (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ)
    (hd : Set.InjOn a (Set.Iio n)) (u : ℝ) :
    Real.log (Matrix.det (Real.exp u • (fun i j => 1 / (a i + a j) :
      Matrix (Fin n) (Fin n) ℝ))) =
      ∑ i : Fin n, (u - Real.log (2 * a i) +
        2 * ∑ j ∈ Finset.range i, Real.log |(a i - a j) / (a i + a j)|) := by
  classical
  have hratio (i : Fin n) (j : ℕ) (hj : j ∈ Finset.range i) :
      (a i - a j) / (a i + a j) ≠ 0 := by
    have hji := Finset.mem_range.mp hj
    exact div_ne_zero (sub_ne_zero.mpr (fun h =>
      hji.ne' (hd i.isLt (hji.trans i.isLt) h))) (add_pos (ha _) (ha _)).ne'
  have hr (i : Fin n) : laplaceResidual a i (a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (hratio i)
  have hs (i : Fin n) : 0 < 2 * a i := mul_pos (by norm_num) (ha _)
  have hm (i : Fin n) : laplaceMode a i (a i) ≠ 0 :=
    div_ne_zero (mul_ne_zero (hr i) (Real.sqrt_pos.2 (hs i)).ne') (add_pos (ha _) (ha _)).ne'
  have hp (i : Fin n) : 2 * Real.log (laplaceMode a i (a i)) =
      -Real.log (2 * a i) +
        2 * ∑ j ∈ Finset.range i, Real.log |(a i - a j) / (a i + a j)| := by
    rw [laplaceMode, ← two_mul, Real.log_div (mul_ne_zero (hr i)
      (Real.sqrt_pos.2 (hs i)).ne') (hs i).ne', Real.log_mul (hr i)
      (Real.sqrt_pos.2 (hs i)).ne', Real.log_sqrt (hs i).le, laplaceResidual,
      Real.log_prod (hratio i)]
    simp only [Real.log_abs]
    ring
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j => 1 / (a i + a j)
  change Real.log ((Real.exp u • K).det) = _
  rw [Matrix.det_smul, show K.det = _ from laplace_grid_det a ha n, Real.log_mul (by positivity)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hm i)),
    Real.log_pow, Real.log_exp, Real.log_pow, Real.log_prod (fun i _ => hm i)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Finset.mul_sum, hp,
    sub_eq_add_neg, add_assoc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- Two independent samples hit the same good cell with probability at least
the square of the covered mass divided by the number of cells. Each cell
may already have been intersected with an event on the whole sample. -/
theorem same_cell_product_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cell : ι → Set Ω)
    (hd : Pairwise (Disjoint on cell)) (hm : ∀ i, MeasurableSet (cell i)) :
    (μ.real (⋃ i, cell i)) ^ 2 ≤
      Fintype.card ι * (μ.prod μ).real (⋃ i, cell i ×ˢ cell i) := by
  classical
  have hd' : Pairwise (Disjoint on fun i => cell i ×ˢ cell i) :=
    fun i j hij => (hd hij).set_prod_left _ _
  rw [measureReal_iUnion_fintype hd hm,
    measureReal_iUnion_fintype hd' (fun i => (hm i).prod (hm i))]
  simpa [sq, measureReal_prod_prod] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => μ.real (cell i)))

/-- At the moving Laplace-time cutoff the argument of the cubic differs
from twice the log radius by an absolute constant. -/
theorem moving_cutoff_log_bounds {L : ℝ} (hL : 1 ≤ L) :
    2 * L ≤ (2 * L - Real.log L) + Real.log (2 * L - Real.log L) ∧
    (2 * L - Real.log L) + Real.log (2 * L - Real.log L) ≤ 2 * L + Real.log 2 := by
  have hpos : 0 < L := by linarith
  have hlo : L ≤ 2 * L - Real.log L := by linarith [Real.log_le_self hpos.le]
  have hhi : 2 * L - Real.log L ≤ 2 * L := by linarith [Real.log_nonneg hL]
  have hloglo := Real.log_le_log hpos hlo
  have hloghi := Real.log_le_log (hpos.trans_le hlo) hhi
  rw [Real.log_mul (by norm_num) hpos.ne'] at hloghi
  constructor <;> linarith

end Erdos.Problem524
