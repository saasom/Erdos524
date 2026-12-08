module

public import Erdos.Shared.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Erdos/Problem524/Basic.lean
-/

@[expose] public section

namespace Erdos
namespace Problem524

open Finset
open scoped BigOperators

/-- The one-indexed polynomial sum `∑_{k=1}^n a_k x^k`. -/
noncomputable def poly (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, a (k + 1) * x ^ (k + 1)

/-- The one-indexed partial sum `∑_{k=1}^n a_k`. -/
noncomputable def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, a (k + 1)

/-- The alternating partial sum `∑_{k=1}^n (-1)^k a_k`.

This is the random walk controlling the negative half of the interval. -/
noncomputable def alternatingPartialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  partialSum (fun k => (-1 : ℝ) ^ k * a k) n

theorem partialSum_zero (a : ℕ → ℝ) : partialSum a 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  simp [partialSum, Finset.sum_range_succ]

theorem poly_zero (a : ℕ → ℝ) (x : ℝ) : poly a 0 x = 0 := by
  simp [poly]

theorem poly_succ (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    poly a (n + 1) x = poly a n x + a (n + 1) * x ^ (n + 1) := by
  simp [poly, Finset.sum_range_succ]

/-- Abel summation in the form that exposes nonnegative weights on `[0,1]`.

The usual final term `S_n x^n` has been absorbed into an equivalent identity
with weights on `S_1, ..., S_n` and a terminal weight `x^(n+1)`. -/
theorem abel_identity (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    poly a n x =
      (1 - x) * (∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1)) +
        partialSum a n * x ^ (n + 1) := by
  induction n with
  | zero =>
      simp [poly, partialSum]
  | succ n ih =>
      rw [poly_succ, ih]
      rw [Finset.sum_range_succ]
      rw [partialSum_succ]
      ring_nf

/-- The Abel weights have total mass `x`. -/
theorem abel_weight_sum (n : ℕ) (x : ℝ) :
    (1 - x) * (∑ k ∈ Finset.range n, x ^ (k + 1)) + x ^ (n + 1) = x := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [mul_add]
      calc
        (1 - x) * ∑ k ∈ Finset.range n, x ^ (k + 1) +
              (1 - x) * x ^ (n + 1) + x ^ (n + 1 + 1)
            = (1 - x) * ∑ k ∈ Finset.range n, x ^ (k + 1) + x ^ (n + 1) := by
              rw [pow_succ]
              ring
        _ = x := ih

/-- Deterministic domination on the positive half-interval.

This is the formal core behind the Salem-Zygmund problem: on `[0,1]`, the
polynomial is an Abel average of the ordinary partial sums, so no extra
entropy factor comes from the continuum of `x`. -/
theorem abs_poly_le_of_partial_bound
    (a : ℕ → ℝ) (n : ℕ) {x B : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hB : ∀ m, m ≤ n → |partialSum a m| ≤ B) :
    |poly a n x| ≤ B := by
  have hB0 : 0 ≤ B := by
    have h := hB 0 (Nat.zero_le n)
    simpa [partialSum] using h
  have hxpow_nonneg : ∀ k : ℕ, 0 ≤ x ^ k := fun k => pow_nonneg hx0 k
  have hcoeff_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rw [abel_identity]
  calc
    |(1 - x) * (∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1)) +
        partialSum a n * x ^ (n + 1)|
        ≤ |(1 - x) * (∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1))| +
            |partialSum a n * x ^ (n + 1)| := by
          exact abs_add_le _ _
    _ ≤ (1 - x) * (∑ k ∈ Finset.range n, B * x ^ (k + 1)) +
          B * x ^ (n + 1) := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
            apply mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
            calc
              |∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1)|
                  ≤ ∑ k ∈ Finset.range n, |partialSum a (k + 1) * x ^ (k + 1)| := by
                    exact Finset.abs_sum_le_sum_abs _ _
              _ = ∑ k ∈ Finset.range n, |partialSum a (k + 1)| * x ^ (k + 1) := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    rw [abs_mul, abs_of_nonneg (hxpow_nonneg (k + 1))]
              _ ≤ ∑ k ∈ Finset.range n, B * x ^ (k + 1) := by
                    apply Finset.sum_le_sum
                    intro k hk
                    exact mul_le_mul_of_nonneg_right
                      (hB (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
                      (hxpow_nonneg (k + 1))
          · rw [abs_mul, abs_of_nonneg (hxpow_nonneg (n + 1))]
            exact mul_le_mul_of_nonneg_right (hB n (le_rfl)) (hxpow_nonneg (n + 1))
    _ = B * ((1 - x) * (∑ k ∈ Finset.range n, x ^ (k + 1)) + x ^ (n + 1)) := by
          rw [← Finset.mul_sum]
          ring
    _ = B * x := by
          rw [abel_weight_sum]
    _ ≤ B := by
          calc
            B * x ≤ B * 1 := mul_le_mul_of_nonneg_left hx1 hB0
            _ = B := by ring

/-- Rewrite the polynomial on the negative half-interval as the positive
polynomial of the deterministically sign-changed coefficients. -/
theorem poly_neg_eq_alternating_poly (a : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    poly a n (-y) = poly (fun k => (-1 : ℝ) ^ k * a k) n y := by
  unfold poly
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc]
  nth_rewrite 1 [show (-y) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * y ^ (k + 1) by
    rw [neg_eq_neg_one_mul, mul_pow]]
  ring

/-- The endpoint `x = 1` recovers the ordinary partial sum. -/
theorem poly_one_eq_partialSum (a : ℕ → ℝ) (n : ℕ) :
    poly a n 1 = partialSum a n := by
  simp [poly, partialSum]

/-- The endpoint `x = -1` recovers the alternating partial sum. -/
theorem poly_neg_one_eq_alternatingPartialSum (a : ℕ → ℝ) (n : ℕ) :
    poly a n (-1) = alternatingPartialSum a n := by
  rw [show (-1 : ℝ) = -(1 : ℝ) by ring, poly_neg_eq_alternating_poly]
  simp [poly_one_eq_partialSum, alternatingPartialSum]

/-- Deterministic domination on the negative half-interval, controlled by the
alternating partial sums. -/
theorem abs_poly_le_of_alternating_partial_bound
    (a : ℕ → ℝ) (n : ℕ) {x B : ℝ}
    (hx0 : -1 ≤ x) (hx1 : x ≤ 0)
    (hB : ∀ m, m ≤ n → |alternatingPartialSum a m| ≤ B) :
    |poly a n x| ≤ B := by
  let y := -x
  have hy0 : 0 ≤ y := by
    dsimp [y]
    exact neg_nonneg.mpr hx1
  have hy1 : y ≤ 1 := by
    dsimp [y]
    linarith
  have hB' :
      ∀ m, m ≤ n → |partialSum (fun k => (-1 : ℝ) ^ k * a k) m| ≤ B := by
    intro m hm
    exact hB m hm
  have hx : x = -y := by
    dsimp [y]
    ring
  rw [hx, poly_neg_eq_alternating_poly]
  exact abs_poly_le_of_partial_bound
    (fun k => (-1 : ℝ) ^ k * a k) n hy0 hy1 hB'

/-- Combined deterministic bound on `[-1,1]`.

The full almost-sure theorem follows by applying this pointwise inequality to
Rademacher coefficients, then using the Hartman-Wintner LIL for the ordinary
and alternating random walks. -/
theorem abs_poly_le_of_two_partial_bounds
    (a : ℕ → ℝ) (n : ℕ) {x B : ℝ}
    (hx0 : -1 ≤ x) (hx1 : x ≤ 1)
    (hS : ∀ m, m ≤ n → |partialSum a m| ≤ B)
    (hT : ∀ m, m ≤ n → |alternatingPartialSum a m| ≤ B) :
    |poly a n x| ≤ B := by
  by_cases hx_nonneg : 0 ≤ x
  · exact abs_poly_le_of_partial_bound a n hx_nonneg hx1 hS
  · have hx_nonpos : x ≤ 0 := le_of_not_ge hx_nonneg
    exact abs_poly_le_of_alternating_partial_bound a n hx0 hx_nonpos hT

end Problem524
end Erdos
