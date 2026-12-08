module

public import Erdos.Problem524.ThetaOneInterface
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Erdos/Problem524/PrincipalMinorDet.lean
-/

@[expose] public section

namespace Erdos.Problem524

open Matrix Finset Real

/-- Expanding the determinant in the rows of the identity counts each principal
minor once, including the determinant on the empty index set. -/
theorem det_one_add_eq_sum_principal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) :
    (1 + M).det = ∑ s : Finset ι, (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  classical
  rw [add_comm]
  refine (detRowAlternating.map_add_univ M (1 : Matrix ι ι R)).trans ?_
  apply sum_congr rfl
  intro s _
  let P : Matrix ι ι R := s.piecewise M (1 : Matrix ι ι R)
  change P.det = _
  rw [twoBlockTriangular_det P (· ∈ s)]
  · have hA : P.toSquareBlockProp (· ∈ s) = M.submatrix Subtype.val Subtype.val := by
      ext i j
      simp only [toSquareBlockProp, toBlock, submatrix_apply]
      simp [P, Finset.piecewise, i.property]
    have hD : P.toSquareBlockProp (· ∉ s) = 1 := by
      ext i j
      simp only [toSquareBlockProp, toBlock, submatrix_apply]
      simp [P, Finset.piecewise, i.property, Matrix.one_apply, Subtype.ext_iff]
    rw [hA, hD, det_one, mul_one]
    exact congrArg (fun F : Fintype s => @Matrix.det s _ F R _
      (M.submatrix Subtype.val Subtype.val)) (Subsingleton.elim _ _)
  · intro i hi j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [P, Finset.piecewise, hi, hij]

/-- Uniform determinant bound for the regularized covariance at arbitrary
nonnegative mesh nodes. Reindexing the minor allows direct use of the shared
contract even for repeated nodes. -/
theorem CauchyDetUpper.regularized (hDet : CauchyDetUpper) :
    ∃ C u₀ : ℝ, 0 < C ∧ 2 ≤ u₀ ∧ ∀ u ≥ u₀, ∀ (m : ℕ) (t : Fin m → ℝ),
      (∀ i, 0 ≤ t i) → (1 + exp u • cauchyMatrix t).det ≤
        2 ^ m * exp ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2) := by
  obtain ⟨C, u₀, hC, h₀, H⟩ := hDet
  refine ⟨C, u₀, hC, h₀, ?_⟩
  intro u hu m t ht
  rw [det_one_add_eq_sum_principal]
  classical
  calc
    _ ≤ ∑ _s : Finset (Fin m), exp ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2) := by
      apply sum_le_sum
      intro s _
      let e := (Fintype.equivFin s).symm
      rw [← det_submatrix_equiv_self e]
      exact H u hu _ (fun i => t (e i)) (fun i => ht (e i))
    _ = _ := by simp

end Erdos.Problem524
