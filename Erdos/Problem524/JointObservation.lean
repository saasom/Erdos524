module

public import Erdos.Problem524.CubeCollision
public import Erdos.Problem524.MixedGramDet

/-!
# Erdos/Problem524/JointObservation.lean
-/

@[expose] public section

open MeasureTheory Real Matrix Finset

namespace Erdos.Problem524

/-- A single collision for two observation lists. The short rows enter the
determinant only through their individual squared lengths. -/
theorem joint_observation_cost {n m d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin d) (Fin n) ℝ)
    {D U : ℝ} (hD : (1 + A * Aᴴ).det ≤ D) (hU : ∀ j, 1 + ∑ i, S j i ^ 2 ≤ U)
    (B T : Set (Fin n → ℝ)) (hB : MeasurableSet B) (hp : 3 / 4 ≤ (gaussianCoeffs n).real B)
    (hT : ∀ x ∈ B, ∀ y ∈ B, let g := fun i => (x i - y i) / sqrt 2
      (∀ j, |(A *ᵥ g) j| ≤ 1 / sqrt 2) → (∀ j, |(S *ᵥ g) j| ≤ 1 / sqrt 2) → g ∈ T) :
    1 ≤ 4 * (3 * sqrt (2 * π * exp 1)) ^ (m + d) * sqrt (D * U ^ d) *
      (gaussianCoeffs n).real T := by
  let e : Fin m ⊕ Fin d ≃ Fin (m + d) := finSumFinEquiv
  let Z : Matrix (Fin (m + d)) (Fin n) ℝ :=
    fun i => Sum.elim (fun r => A r) (fun r => S r) (e.symm i)
  let P := 1 + Z * Zᴴ
  let Q := P.submatrix e e
  have hpd : P.PosDef := PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose Z)
  have hblock : Q.toBlocks₁₁ = 1 + A * Aᴴ := by
    ext i j
    simp only [Q, P, toBlocks₁₁, submatrix_apply, of_apply, Matrix.add_apply, Matrix.one_apply,
      mul_apply, conjTranspose_apply, star_trivial]
    simp [Z]
  have hdiag (j : Fin d) : Q (.inr j) (.inr j) = 1 + ∑ i, S j i ^ 2 := by
    simp only [Q, P, submatrix_apply, Matrix.add_apply, Matrix.one_apply_eq,
      mul_apply, conjTranspose_apply, star_trivial]
    simp [Z, sq]
  have hdet := det_mixed_observations (hpd.submatrix e.injective)
    (fun j => (hdiag j).trans_le (hU j))
  have hpow : 0 ≤ U ^ d := by
    cases d with
    | zero => simp
    | succ d => exact pow_nonneg ((by positivity : 0 ≤ 1+∑ i, S 0 i ^ 2).trans (hU 0)) _
  have hcost : P.det ≤ D * U ^ d := by
    rw [hblock] at hdet
    exact ((det_submatrix_equiv_self e P).ge.trans hdet).trans
      (mul_le_mul_of_nonneg_right hD hpow)
  let C := 3 * sqrt (2 * π * exp 1)
  have hh := gaussian_cube_collision Z B hB hp
  have hr : 0 < 4 * (C ^ (m + d) * sqrt P.det) := by
    have := hpd.det_pos
    dsimp [C]
    positivity
  have low := (div_le_iff₀ hr).mp hh
  have incl := measureReal_mono (μ := gaussianCoeffs n) (s₂ := T) (s₁ :=
      {g | ‖Z *ᵥ g‖ ≤ 1 / sqrt 2 ∧ ∃ x ∈ B, ∃ y ∈ B, g = fun i => (x i - y i) / sqrt 2}) (by
    rintro g ⟨hg, x, hx, y, hy, rfl⟩
    have obs := (pi_norm_le_iff_of_nonneg (by positivity)).mp hg
    apply hT x hx y hy
    · intro j
      simpa [Z, mulVec] using obs (e (.inl j))
    · intro j
      simpa [Z, mulVec] using obs (e (.inr j))) (measure_ne_top _ _)
  apply low.trans
  rw [mul_comm, ← mul_assoc]
  gcongr

end Erdos.Problem524
