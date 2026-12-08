module

public import Erdos.Problem524.LongAnalyticChart
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdos/Problem524/ThetaOneParameters.lean
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace Erdos.Problem524

private lemma eventually_const_le_mul (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, a ≤ c * L := by
  filter_upwards [eventually_ge_atTop (a / c)] with L h
  rwa [mul_comm, ← div_le_iff₀ hc]

/-- The two chart truncations, the regularized Cauchy scale, and the mesh
cardinalities at the moving cutoff. -/
theorem thetaOne_chart_parameters (u₀ : ℝ) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      ∃ b M d d₀ : ℕ, ∃ u : ℝ,
        0 < d ∧ 2 * π * exp 1 * d ≤ M ∧
        ((b * (M + 1) : ℕ) : ℝ) ≤ U * L ^ 2 ∧ (d₀ : ℝ) ≤ V * L ∧
        (1 / 2 : ℝ) ^ d₀ * (16 * exp (2 * L)) ≤ exp (-L) / 4 ∧
        (1 / 2 : ℝ) ^ d * (16 * longSeriesConstant) ≤ sqrt L * exp (-L) / 16 ∧
        16 * (longSeriesConstant * exp (-(b : ℝ) / 2)) ≤ sqrt L * exp (-L) / 4 ∧
        exp u = 16 / (sqrt L * exp (-L)) ^ 2 ∧ u₀ ≤ u ∧ 0 ≤ u ∧ u ≤ 3 * L ∧
        u + log u ≤ 2 * L + log 48 := by
  let C := longSeriesConstant
  have hC : 0 < C := longSeriesConstant_pos
  let h := max 0 (2 * log (64 * C))
  have hh : 0 ≤ h := le_max_left ..
  let A := 2 / log 2 + 2
  let P := 2 * π * exp 1
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hβ : 0 < exp 2 * log 2 - 3 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 5 / 2)
        (by linarith [exp_one_gt_d9] : 5 / 2 ≤ exp 1)) hlog.le, log_two_gt_d9]
  refine ⟨(3 + h) * (P * A + 2), exp 2 + 2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop u₀, eventually_ge_atTop (log 16),
    eventually_ge_atTop (2 * log 16),
    eventually_const_le_mul (log (256 * C)) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_const_le_mul (log 64) hβ] with L hL h₀ h16 hpad hmargin hshort
  have hLp : 0 < L := by linarith
  let l := L - log L / 2
  have hlo : L / 2 ≤ l := by dsimp [l]; linarith [log_le_self hLp.le]
  have hhi : l ≤ L := by dsimp [l]; linarith [log_nonneg hL]
  have hl : 0 < l := (half_pos hLp).trans_le hlo
  have hr : sqrt L * exp (-L) = exp (-l) := by
    rw [show sqrt L = exp (log L / 2) by rw [exp_half, exp_log hLp], ← exp_add]
    congr 1
    dsimp [l]
    ring
  let b := ⌈2 * l + h⌉₊
  let d := ⌈2 * l / log 2⌉₊ + 1
  let M := ⌈P * d⌉₊
  let d₀ := ⌈exp 2 * L⌉₊ + 1
  let u := 2 * l + log 16
  have hd : 2 * l / log 2 ≤ (d : ℝ) := by
    dsimp [d]; push_cast; linarith [Nat.le_ceil (2 * l / log 2)]
  have hd' : (d : ℝ) ≤ A * L := by
    dsimp [d, A]; push_cast
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * l / log 2)
    have hx := div_le_div_of_nonneg_right (show 2 * l ≤ 2 * L by linarith) hlog.le
    simp only [div_eq_mul_inv] at he hx ⊢
    linarith only [he, hx, hL]
  have hb := Nat.le_ceil (2 * l + h)
  have hb' : (b : ℝ) ≤ (3 + h) * L := by
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * l + h)
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left hL hh]
  have hm' : (M : ℝ) + 1 ≤ (P * A + 2) * L := by
    dsimp [M]
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ P * d)
    linarith only [he, mul_le_mul_of_nonneg_left hd' hP.le, hL]
  have hd₀ : exp 2 * L ≤ (d₀ : ℝ) := by
    dsimp [d₀]; push_cast; linarith [Nat.le_ceil (exp 2 * L)]
  have hu : u ≤ 3 * L := by dsimp [u]; linarith
  have hup : 0 < u := by dsimp [u]; positivity [log_pos (by norm_num : (1 : ℝ)<16)]
  refine ⟨b, M, d, d₀, u, Nat.succ_pos _, Nat.le_ceil _,?_,?_,?_,?_,?_,?_,?_, hup.le, hu,?_⟩
  · push_cast
    calc
      _ ≤ ((3 + h) * L) * ((P * A + 2) * L) := by gcongr
      _ = _ := by ring
  · dsimp [d₀]; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ exp 2 * L)]
  · have he : (1 / 2 : ℝ) ^ d₀ = exp (-(d₀ : ℝ) * log 2) := by
      rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num)]
      simp
    rw [he, le_div_iff₀ (by norm_num)]
    have hh' := mul_le_mul_of_nonneg_right hd₀ hlog.le
    have h := exp_le_exp.mpr (show log 64 + (-(d₀ : ℝ) * log 2) + 2 * L ≤ -L by
      linarith only [hh',hshort])
    rw [exp_add, exp_add, exp_log (by norm_num)] at h
    linarith only [h]
  · rw [hr, le_div_iff₀ (by norm_num)]
    have he : (1 / 2 : ℝ) ^ d = exp (-(d : ℝ) * log 2) := by
      rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num), ← inv_pow]; norm_num
    rw [he]
    have hx := (div_le_iff₀ hlog).mp hd
    have h := exp_le_exp.mpr (show log (256 * C) - (d : ℝ) * log 2 ≤ -l by
      linarith only [hmargin, hx, hlo])
    rw [sub_eq_add_neg, exp_add, exp_log (by positivity)] at h
    dsimp only [C] at h
    rw [neg_mul]
    linarith only [h]
  · rw [hr, le_div_iff₀ (by norm_num)]
    have hh' := le_max_right 0 (2 * log (64 * C))
    have he := exp_le_exp.mpr (show log (64 * C) + (-(b : ℝ) / 2) ≤ -l by
      change 2 * l + h ≤ (b : ℝ) at hb
      change 2 * log (64 * C) ≤ h at hh'
      linarith)
    rw [exp_add, exp_log (by positivity)] at he
    dsimp only [C] at he
    linarith only [he]
  · rw [hr, show exp u = exp (2 * l) * 16 by rw [exp_add, exp_log (by norm_num)]]
    rw [← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
    push_cast
    ring_nf
  · dsimp [u]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
  · have hcut := (moving_cutoff_log_bounds hL).2
    rw [show 2 * L - log L = 2 * l by dsimp [l]; ring] at hcut
    have hx := log_le_log hup (show u ≤ (3 / 2) * (2 * l) by dsimp [u]; linarith)
    rw [log_mul (by norm_num) (by positivity)] at hx
    rw [show (48 : ℝ) = 16 * ((3 / 2) * 2) by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    dsimp only [u]
    linarith only [hx, hcut]

end Erdos.Problem524
