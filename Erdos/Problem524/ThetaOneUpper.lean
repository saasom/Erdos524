module

public import Erdos.Problem524.CauchyPotentialWitness
public import Erdos.Problem524.FiniteUpperSmallBall

/-!
# Erdos/Problem524/ThetaOneUpper.lean
-/

@[expose] public section

namespace Erdos.Problem524

open Finset Real Quantile

/-- A direct mesh comparison at original Laplace times at least `2L`. -/
theorem finiteGaussSmallBall_quantile_upper {L : ℝ} {n : ℕ} (hL : max 2 scale ≤ L)
    (hn' : exp (4 * L) ≤ (n : ℝ)) :
    finiteGaussSmallBall n (exp (-L)) ≤
      exp (-(2 / (3 * π ^ 2)) * L ^ 3 + (4 + scale) * L ^ 2) := by
  have hL2 := (le_max_left ..).trans hL
  have hLpos : 0 < L := by linarith
  let m := count L
  have hmL : (m : ℝ) ≤ L ^ 2 := count_le hLpos.le
  let H := L + log (2 * L) / 2
  let t := fun j : ℕ => exp (gridLog H scale j)
  have htimes (i : Fin m) : 2 * L ≤ t i := by
    rw [← exp_log (mul_pos (by norm_num : (0 : ℝ) < 2) hLpos)]
    apply exp_le_exp.mpr
    have h := (gridLog_bounds hLpos.le H i).1
    dsimp only [H] at *
    linarith
  have hnpos : 0 < n := by exact_mod_cast (exp_pos _).trans_le hn'
  let e := 2 * exp (-(4 * L))
  have hmesh : m * e ≤ exp (-L) ^ 2 := by
    have hx : 2 * (m : ℝ) ≤ exp (2 * L) := by
      have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * L by positivity)
      nlinarith
    calc
      _ ≤ exp (2 * L) * exp (-(4 * L)) := by dsimp [e]; rw [← mul_assoc, mul_comm (m : ℝ)]; gcongr
      _ = _ := by rw [← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
  have hh := finiteGaussSmallBall_mul_pivots (n := n) (m := m) t (fun _ => exp_pos _)
    (exp_pos (-L)) (show 0 ≤ e by dsimp [e]; positivity) hmesh (by
      intro i j
      let z := t i + t j
      have hz : 4 * L ≤ z := by dsimp [z]; linarith [htimes i, htimes j]
      have hz1 : 1 ≤ z := by linarith
      apply (finiteGaussCov_error hnpos _ i j (by change 0 < z; linarith only [hz1])).trans
      have hl : 1 / (n : ℝ) ≤ exp (-(4 * L)) := by
        rw [one_div, exp_neg]
        exact inv_anti₀ (exp_pos _) hn'
      have hr : exp (-z) / z ≤ exp (-(4 * L)) :=
        (div_le_self (exp_pos _).le hz1).trans (exp_le_exp.mpr (by linarith))
      change 1 / (n : ℝ) + exp (-z) / z ≤ 2 * exp (-(4 * L))
      linarith)
  have hw := pivot_product hL H
  have hh' := (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ finiteGaussSmallBall n (exp (-L)) from ENNReal.toReal_nonneg)).trans hh
  apply (le_div_iff₀ (exp_pos _)).mpr hh' |>.trans
  rw [← exp_nat_mul, ← exp_add, ← exp_sub]
  apply exp_le_exp.mpr
  change (m : ℝ) / 2 + m * -L -
    (m * (-H + log (2 * L) / 2) + L ^ 3 / scale ^ 2 / 3 - (4 + scale) * L ^ 2 + m / 2) ≤ _
  dsimp only [H]
  rw [scale_sq]
  ring_nf
  rfl

/-- Finite Gaussian upper bound with quadratic remainder on the moving quantile grid. -/
theorem finiteGaussSmallBallThetaOne_upper :
    ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
      ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * exp (4 * L) ≤ (n : ℝ) →
        finiteGaussSmallBall n (exp (-L)) ≤
          exp (-(2 / (3 * π ^ 2)) * L ^ 3 + K * L ^ 2) := by
  have ha := one_le_scale
  refine ⟨4 + scale, max 2 scale, 1, by linarith, le_max_left .., zero_lt_one, ?_⟩
  intro n L hL hn
  have hL2 := (le_max_left ..).trans hL
  apply finiteGaussSmallBall_quantile_upper hL
  simp only [one_mul] at hn
  exact le_trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by linarith : 1 ≤ L))) hn

end Erdos.Problem524
