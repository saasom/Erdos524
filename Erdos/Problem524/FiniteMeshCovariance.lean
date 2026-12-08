module

public import Erdos.Problem524.FiniteUpperSmallBall
public import Erdos.Problem524.PrincipalMinorDet
public import Mathlib.Analysis.Matrix.Order

/-!
# Erdos/Problem524/FiniteMeshCovariance.lean
-/

@[expose] public section

open Matrix Real Finset
open scoped MatrixOrder

namespace Erdos.Problem524

theorem cauchyMatrix_psd {m : ℕ} (t : Fin m → ℝ) : (cauchyMatrix t).PosSemidef := by
  let a := fun j : ℕ => if h : j < m then exp (t ⟨j, h⟩) else 1
  have ha (j) : 0 < a j := by dsimp [a]; split <;> positivity
  have h := laplace_grid_gram a ha m
  let A : Matrix (Fin m) (Fin m) ℝ := fun i j => laplaceMode a j (a i)
  have hA : A * Aᴴ = cauchyMatrix t := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold cauchyMatrix
    simpa [A, a] using h
  rw [← hA]
  exact posSemidef_self_mul_conjTranspose _

/-- Monotonicity under a PSD perturbation of a positive definite matrix. -/
theorem det_le_of_posDef_of_sub_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hab : (B - A).PosSemidef) : A.det ≤ B.det := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  have hg : Cᴴ * (Cᴴ)ᴴ = A := by simpa [star_eq_conjTranspose] using hC.symm
  have hn := ha.det_pos.ne'
  rw [← hg, det_mul] at hn
  simpa only [hg] using det_gram_le_of_psd_sub B Cᴴ
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)) (hg ▸ hab)

/-- Finite-degree regularized determinant comparison. The continuum tail is a
diagonal conjugate of the full Cauchy matrix. Only the quadrature error is
charged to the identity shift. -/
theorem finite_longMesh_det_le {n m : ℕ} (hn : 0 < n) (t : Fin m → ℝ)
    {L v : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (hsmall : (m : ℝ) * (v * L / n) ≤ 1 / 2) :
    (1 + (v * L) • finiteGaussCov n (fun i => L * exp (t i))).det ≤
      (3 / 2 : ℝ) ^ m * (1 + v • cauchyMatrix t).det := by
  let s := fun i => L * exp (t i)
  let F := (v * L) • finiteGaussCov n s
  let W := cauchyMatrix t
  let D := diagonal (fun i => exp (-s i))
  let tail := D * W * Dᴴ
  let C := v • (W - tail)
  have hW : W.PosSemidef := cauchyMatrix_psd t
  have htail : tail.PosSemidef := hW.mul_mul_conjTranspose_same _
  have hF : F.PosSemidef := (finiteGaussCov_psd n s).smul (mul_nonneg hv hL.le)
  have hC : C.IsHermitian := (hW.1.sub htail.1).smul (show IsSelfAdjoint v from rfl)
  have hδ : ∀ i j, |(F - C) i j| ≤ v * L / n := by
    intro i j
    have hz : 0 < s i + s j := by dsimp [s]; positivity
    have ht : tail i j = exp (-(s i + s j)) / (exp (t i) + exp (t j)) := by
      simp [tail, D, W, cauchyMatrix, mul_diagonal, diagonal_mul, exp_add, neg_add_rev]
      ring
    have hc : C i j = (v * L) * ((1 - exp (-(s i + s j))) / (s i + s j)) := by
      simp only [C, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ht]
      dsimp [W, cauchyMatrix, s]
      rw [← mul_add]
      field_simp
    rw [Matrix.sub_apply, hc]
    change |v * L * _ - v * L * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hv hL.le)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
      (finiteGaussCov_truncated_error hn s i j hz) (mul_nonneg hv hL.le)
  have hp := diagonal_shift_sub_psd (hF.1.sub hC) (by positivity) hδ
    (d := 1 / 2) (by simpa using hsmall)
  have hrem := (htail.smul hv).add ((hW.smul hv).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hdiff : ((3 / 2 : ℝ) • (1 + v • W) - (1 + F)).PosSemidef := by
    convert hp.add hrem using 1
    dsimp only [C]
    module
  have hd := det_le_of_posDef_of_sub_psd (PosDef.one.add_posSemidef hF) hdiff
  simpa only [det_smul, Fintype.card_fin] using hd

end Erdos.Problem524
