module

public import Erdos.Problem524.FiniteLindeberg
public import Erdos.Problem524.SmallBallInterface
public import Erdos.Problem524.UpperEnvelope

/-!
# Erdos/Problem524/TwoEndpointTransfer.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Erdos.Problem1144

namespace Erdos.Problem524

theorem abs_poly_le_polyMax (a : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    |poly a n x| ≤ polyMax a n := by
  apply le_csSup (isCompact_Icc.bddAbove_image (f := fun x => |poly a n x|) ?_)
  · exact ⟨x, hx, rfl⟩
  · unfold poly
    fun_prop

theorem polyMax_le_iff (a : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    polyMax a n ≤ r ↔ ∀ x ∈ Icc (-1) 1, |poly a n x| ≤ r := by
  constructor
  · exact fun h x hx => (abs_poly_le_polyMax a n hx).trans h
  · intro h
    unfold polyMax
    apply csSup_le
    · exact ⟨_, 1, by norm_num, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Relative to the new origin, the first fresh coefficient has degree one. -/
theorem poly_add_block (a : ℕ → ℝ) (m h : ℕ) (x : ℝ) :
    poly a (m+h) x = poly a m x + x^m * poly (fun k => a (m+k)) h x := by
  simp only [poly, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_assoc, pow_add]
  ring

theorem polyMax_add_block_le (a : ℕ → ℝ) (m h : ℕ) :
    polyMax a (m+h) ≤ polyMax a m + polyMax (fun k => a (m+k)) h := by
  apply (polyMax_le_iff ..).2
  intro x hx
  rw [poly_add_block]
  apply (abs_add_le ..).trans
  apply add_le_add (abs_poly_le_polyMax _ _ hx)
  rw [abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (abs_le.mpr hx))).trans (abs_poly_le_polyMax _ _ hx)

/-- Evaluate either exponential endpoint directly in the finite Gaussian interface.
This is an identity for arbitrary real coefficients. -/
theorem poly_endpoint_div_sqrt (a : ℕ → ℝ) (n : ℕ) (σ t : ℝ) :
    poly a n (σ * Real.exp (-t/n)) / Real.sqrt n =
      finiteGaussPoly n (fun i => a (i.val+1) * σ^(i.val+1)) t := by
  rw [finiteGaussPoly, poly, ← Fin.sum_univ_eq_sum_range, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

noncomputable def endpointSup (a : ℕ → ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  ⨆ t : Ici (0 : ℝ), |poly a n (σ * Real.exp (-t.val/n))| / Real.sqrt n

private theorem endpoint_mem {σ : ℝ} (hσ : |σ| ≤ 1) (n : ℕ) (t : Ici (0 : ℝ)) :
    σ * Real.exp (-t.val/n) ∈ Icc (-1) 1 := by
  apply abs_le.mp
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_one₀ hσ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property)
      (Nat.cast_nonneg _)))

theorem polyMax_div_sqrt_eq_max_endpoints (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    polyMax a n / Real.sqrt n = max (endpointSup a n 1) (endpointSup a n (-1)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  have bound (σ : ℝ) (hσ : |σ| ≤ 1) (t : Ici (0:ℝ)) :
      |poly a n (σ * Real.exp (-t.val/n))| / Real.sqrt n ≤ polyMax a n / Real.sqrt n :=
    div_le_div_of_nonneg_right (abs_poly_le_polyMax _ _ (endpoint_mem hσ n t)) hs.le
  have atTime (σ : ℝ) (hσ : |σ| ≤ 1) (t : Ici (0:ℝ)) :
      |poly a n (σ * Real.exp (-t.val/n))| / Real.sqrt n ≤ endpointSup a n σ :=
    le_ciSup ⟨_, forall_mem_range.2 (bound σ hσ)⟩ t
  apply le_antisymm
  · apply (div_le_iff₀ hs).2
    apply (polyMax_le_iff ..).2
    intro x hx
    apply (div_le_iff₀ hs).1
    by_cases hz : x = 0
    · subst x
      simp only [poly, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
        abs_zero, zero_div]
      exact (div_nonneg (abs_nonneg _) hs.le).trans
        ((atTime 1 (by norm_num) ⟨0, by simp⟩).trans (le_max_left ..))
    have hp := abs_pos.mpr hz
    let t : Ici (0:ℝ) := ⟨-Real.log |x| * n, mul_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hp.le (abs_le.mpr hx))) hn'.le⟩
    have he : Real.exp (-t.val/n) = |x| := by
      dsimp [t]
      rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hn'.ne', Real.exp_log hp]
    rcases lt_or_gt_of_ne hz with h | h
    · have hb := atTime (-1) (by norm_num) t
      rw [he, abs_of_neg h, neg_one_mul, neg_neg] at hb
      exact hb.trans (le_max_right ..)
    · have hb := atTime 1 (by norm_num) t
      rw [he, abs_of_pos h, one_mul] at hb
      exact hb.trans (le_max_left ..)
  · exact max_le (ciSup_le (bound 1 (by norm_num))) (ciSup_le (bound (-1) (by norm_num)))

end Erdos.Problem524
