module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Erdos/Problem524/LaplaceGram.lean
-/

@[expose] public section

namespace Erdos.Problem524

open Finset Matrix

/-- Residual factor after the first `m` sampling nodes. -/
noncomputable def laplaceResidual (a : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ range m, (x - a k) / (x + a k)

/-- The real feature added at the next projection step. -/
noncomputable def laplaceMode (a : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  laplaceResidual a m x * Real.sqrt (2 * a m) / (x + a m)

/-- Finite rank expansion with its exact residual kernel. -/
theorem laplace_kernel_expansion (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (m : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∑ k ∈ range m, laplaceMode a k x * laplaceMode a k y) +
      laplaceResidual a m x * laplaceResidual a m y / (x + y) = 1 / (x + y) := by
  induction m with
  | zero => simp [laplaceResidual]
  | succ m ih =>
    rw [sum_range_succ, add_assoc, ← ih]
    congr 1
    simp only [laplaceMode, laplaceResidual, prod_range_succ]
    have hs := Real.sq_sqrt (show 0 ≤ 2 * a m from mul_nonneg (by norm_num) (ha m).le)
    field_simp [ne_of_gt (add_pos hx (ha m)), ne_of_gt (add_pos hy (ha m)),
      ne_of_gt (add_pos hx hy)]
    linear_combination (∏ k ∈ range m, (x - a k) / (x + a k)) *
      (∏ k ∈ range m, (y - a k) / (y + a k)) * (x + y) * hs

private theorem laplaceResidual_at_node (a : ℕ → ℝ) {i m : ℕ} (hi : i < m) :
    laplaceResidual a m (a i) = 0 :=
  prod_eq_zero (mem_range.mpr hi) (by simp)

/-- On the sampling grid the modes give a triangular Gram factor, valid
also when two nodes coincide. -/
theorem laplace_grid_gram (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) :
    let C : Matrix (Fin n) (Fin n) ℝ := fun i j => laplaceMode a j (a i)
    C * C.transpose = (fun i j => 1 / (a i + a j) : Matrix (Fin n) (Fin n) ℝ) := by
  intro C
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simpa [C, ← Fin.sum_univ_eq_sum_range, laplaceResidual_at_node a i.isLt]
    using laplace_kernel_expansion a ha n (ha i) (ha j)

/-- Exact Cauchy determinant in product-of-pivots form. -/
theorem laplace_grid_det (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) :
    Matrix.det (fun i j => 1 / (a i + a j) : Matrix (Fin n) (Fin n) ℝ) =
      (∏ i : Fin n, laplaceMode a i (a i)) ^ 2 := by
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => laplaceMode a j (a i)
  have h : C.BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp [C, laplaceMode, laplaceResidual_at_node a (show i.val < j.val from hij)]
  rw [← laplace_grid_gram a ha n]
  change (C * C.transpose).det = _
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular C h, sq]

end Erdos.Problem524
