module

public import Erdos.Problem524.FiniteMeshCovariance

/-!
# Erdos/Problem524/MixedGramDet.lean
-/

@[expose] public section

open Matrix Finset

namespace Erdos.Problem524

/-- Fischer's inequality on the two diagonal blocks of a positive definite
matrix. In the mixed observation Gram this keeps all long/short correlations. -/
theorem det_le_diagonal_blocks {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {M : Matrix (I ⊕ J) (I ⊕ J) ℝ} (h : M.PosDef) :
    M.det ≤ M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have ha : A.PosDef := h.submatrix Sum.inl_injective
  have hd : D.PosDef := h.submatrix Sum.inr_injective
  have hba : Bᴴ = M.toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun h.1 (Sum.inr i)) (Sum.inl j)
  have he : fromBlocks A B Bᴴ D = M := by rw [hba]; exact fromBlocks_toBlocks M
  let _ := ha.isUnit.invertible
  have hp := (PosDef.fromBlocks₁₁ B D ha).mp (he ▸ h.posSemidef)
  have hb := ha.posSemidef.inv.conjTranspose_mul_mul_same B
  rw [← he, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  change A.det * _ ≤ A.det * D.det
  apply mul_le_mul_of_nonneg_left _ ha.det_pos.le
  by_cases hz : (D - Bᴴ * A⁻¹ * B).det = 0
  · rw [hz]; exact hd.det_pos.le
  · have hpos := hp.isHermitian.posDef_iff_eigenvalues_pos.mpr (fun i => by
        apply lt_of_le_of_ne (hp.eigenvalues_nonneg i)
        intro heq
        apply hz
        rw [hp.1.det_eq_prod_eigenvalues]
        exact prod_eq_zero (mem_univ i) (by simpa using heq.symm))
    exact det_le_of_posDef_of_sub_psd hpos (by simpa using hb)

/-- Hadamard's diagonal product bound, obtained by splitting off the last
coordinate at each step. -/
theorem posDef_det_le_prod_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.PosDef) :
    M.det ≤ ∏ i, M i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let P := M.submatrix e e
    have hp : P.PosDef := h.submatrix e.injective
    have hh := det_le_diagonal_blocks hp
    have ht := ih P.toBlocks₁₁ (hp.submatrix Sum.inl_injective)
    rw [det_fin_one] at hh
    rw [← det_submatrix_equiv_self e M, Fin.prod_univ_castSucc]
    apply hh.trans
    exact mul_le_mul_of_nonneg_right ht (h.posSemidef.diag_nonneg (i := Fin.last n))

/-- The short block pays only for its diagonal variances, with no independence
assumption between the two lists. -/
theorem det_mixed_observations {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    {M : Matrix (I ⊕ Fin d) (I ⊕ Fin d) ℝ} (h : M.PosDef) {a : ℝ}
    (ha : ∀ j : Fin d, M (.inr j) (.inr j) ≤ a) :
    M.det ≤ M.toBlocks₁₁.det * a ^ d := by
  apply (det_le_diagonal_blocks h).trans
  apply mul_le_mul_of_nonneg_left _ (h.submatrix Sum.inl_injective).det_pos.le
  apply (posDef_det_le_prod_diag _ (h.submatrix Sum.inr_injective)).trans
  simpa using prod_le_prod₀ (s := univ) (fun i _ => h.posSemidef.diag_nonneg (i := .inr i))
    (fun i _ => ha i)

end Erdos.Problem524
