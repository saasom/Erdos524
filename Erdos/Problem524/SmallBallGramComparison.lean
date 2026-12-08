module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Erdos/Problem524/SmallBallGramComparison.lean
-/

@[expose] public section

namespace Erdos.Problem524
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_shift_eq_prod {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (d : ℝ) :
    (d • (1 : Matrix ι ι ℝ) + A).det = ∏ i, (d + hA.eigenvalues i) := by
  let U := Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have he : d • (1 : Matrix ι ι ℝ) + A =
      U (d • 1 + diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    simp only [map_add, map_smul, map_one, U]
    rw [← hA.spectral_theorem]
  rw [he, Unitary.conjStarAlgAut_apply, det_mul_comm, ← mul_assoc]
  simp only [Unitary.coe_star_mul_self, one_mul]
  have hd : d • (1 : Matrix ι ι ℝ) = diagonal (fun _ => d) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, diagonal_add, det_diagonal]
  rfl

/-- If a positive Gram factor fits below a matrix in the Loewner order,
its squared determinant bounds the larger determinant. -/
theorem det_gram_le_of_psd_sub (B C : Matrix ι ι ℝ) (hC : IsUnit C.det)
    (h : (B - C * Cᴴ).PosSemidef) : (C * Cᴴ).det ≤ B.det := by
  let D := C⁻¹ * (B - C * Cᴴ) * (C⁻¹)ᴴ
  have hD : D.PosSemidef := h.mul_mul_conjTranspose_same _
  have hd : 1 ≤ (1 + D).det := by
    rw [← one_smul ℝ (1 : Matrix ι ι ℝ), det_shift_eq_prod hD.1]
    exact one_le_prod₀ fun i _ => by linarith [hD.eigenvalues_nonneg i]
  have he : C * (1 + D) * Cᴴ = B := by
    have hh : (C⁻¹)ᴴ * Cᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hC, conjTranspose_one]
    simp only [D, mul_add, mul_one, add_mul, ← mul_assoc, mul_nonsing_inv _ hC, one_mul]
    rw [mul_assoc, hh, mul_one]
    abel
  rw [← he, det_mul, det_mul, det_mul]
  have hn : 0 ≤ C.det * Cᴴ.det := by simp [mul_self_nonneg]
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hd)]

/-- Entrywise perturbation by at most `e` costs at most `card ι * e` on the diagonal. -/
theorem diagonal_shift_sub_psd {E : Matrix ι ι ℝ} (hE : E.IsHermitian)
    {e d : ℝ} (he : 0 ≤ e) (h : ∀ i j, |E i j| ≤ e)
    (hd : Fintype.card ι * e ≤ d) : (d • (1 : Matrix ι ι ℝ) - E).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(isHermitian_one.smul (show IsSelfAdjoint d from rfl)).sub hE, fun x => ?_⟩
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  calc
    x ⬝ᵥ E *ᵥ x ≤ ∑ i, ∑ j, |x i| * e * |x j| := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      calc
        _ ≤ |x i * (E i j * x j)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul, abs_mul, ← mul_assoc]; gcongr; exact h i j
    _ = e * (∑ i, |x i|) ^ 2 := by simp only [← mul_sum, ← sum_mul, pow_two]; ring
    _ ≤ e * ((Fintype.card ι : ℝ) * ∑ i, (x i) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ he
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |x i|)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm e]
      apply mul_le_mul_of_nonneg_right hd
        (show 0 ≤ ∑ i, (x i) ^ 2 by positivity) |>.trans_eq
      simp [dotProduct, pow_two]

end Erdos.Problem524
