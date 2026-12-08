module

public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic

/-!
# Erdos/Problem524/SmallBallSqrtSum.lean
-/

@[expose] public section

namespace Erdos.Problem524

open Real Finset

/-- Right-endpoint square-root sum used for the quantile grid and the mode count. -/
theorem sum_sqrt_succ_lower (m : ℕ) :
    2 * sqrt m ^ 3 ≤ 3 * ∑ i ∈ range m, sqrt ((i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    let b := sqrt ((m : ℝ) + 1)
    let a := sqrt m
    have hab : b ^ 2 - a ^ 2 = 1 := by
      dsimp only [b, a]
      rw [sq_sqrt (by positivity), sq_sqrt (Nat.cast_nonneg _)]
      ring
    have h := mul_nonneg (sq_nonneg (b - a))
      (show 0 ≤ b + 2 * a from add_nonneg (sqrt_nonneg _) (by dsimp [a]; positivity))
    change 2 * b ^ 3 ≤ 3 * ((∑ i ∈ range m, sqrt ((i : ℝ) + 1)) + b)
    change 2 * a ^ 3 ≤ _ at ih
    nlinarith [congrArg (fun x => b * x) hab]

end Erdos.Problem524
