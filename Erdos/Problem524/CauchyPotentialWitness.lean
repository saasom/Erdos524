module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Erdos.Problem524.ThetaOneInterface
public import Erdos.Problem524.LogTanhIntegral
public import Erdos.Problem524.SmallBallSqrtSum

/-!
# Erdos/Problem524/CauchyPotentialWitness.lean
-/

@[expose] public section

namespace Erdos.Problem524.Quantile

open Finset Real

noncomputable def rootIndex (i : ℕ) := sqrt ((i : ℝ) + 1)

private lemma rootIndex_pos (i : ℕ) : 0 < rootIndex i := by unfold rootIndex; positivity

private lemma rootIndex_sq (i : ℕ) : rootIndex i ^ 2 = (i : ℝ) + 1 := sq_sqrt (by positivity)

-- The square root inverts the cumulative mass measured from the right endpoint.
noncomputable def gridLog (L a : ℝ) (i : ℕ) := 2 * L - 2 * a * rootIndex i

private lemma quantile_gap {a : ℝ} (ha : 0 < a) (L : ℝ) {i k : ℕ} (hk : k < i) :
    (k + 1 : ℝ) * (a / rootIndex i) ≤ gridLog L a (i - 1 - k) - gridLog L a i := by
  rw [mul_div_assoc', div_le_iff₀ (rootIndex_pos i)]
  have hn : i - 1 - k + (k + 1) = i := by omega
  have hr := congrArg (fun k : ℕ => (k : ℝ)) hn
  push_cast at hr
  unfold gridLog
  have h : (k + 1 : ℝ) ≤ 2 * (rootIndex i - rootIndex (i - 1 - k)) * rootIndex i := by
    nlinarith [sq_nonneg (rootIndex i - rootIndex (i - 1 - k)),
      rootIndex_sq i, rootIndex_sq (i - 1 - k)]
  nlinarith [mul_le_mul_of_nonneg_right h ha.le]

private lemma quantile_pivot_bound {a : ℝ} (ha : 0 < a) (L : ℝ) (i : ℕ) (b : ℝ)
    (hb : ∑ j ∈ range i, logTanhKernel (gridLog L a j - gridLog L a i) ≤ b) :
    exp (-gridLog L a i / 2 - b - 1) ≤
      |laplaceMode (fun j => exp (gridLog L a j)) i (exp (gridLog L a i))| := by
  let u := gridLog L a
  have hlt {j : ℕ} (hj : j < i) : u i < u j := by
    dsimp [u, gridLog]
    have : rootIndex j < rootIndex i :=
      sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hj)
    nlinarith [mul_pos ha (sub_pos.mpr this)]
  have hr : |laplaceResidual (fun j => exp (u j)) i (exp (u i))| =
      exp (-(∑ j ∈ range i, logTanhKernel (u j - u i))) := by
    rw [laplaceResidual, abs_prod, ← sum_neg_distrib, exp_sum]
    exact prod_congr rfl fun j hj => cauchyFactor_abs_exp (hlt (mem_range.mp hj))
  have hd : sqrt (2 * exp (u i)) / (exp (u i) + exp (u i)) =
      (sqrt 2)⁻¹ * exp (-(u i / 2)) := by
    have hh : exp (u i) = exp (u i / 2) ^ 2 := by rw [← exp_nat_mul]; norm_num; ring
    rw [hh, Real.sqrt_mul (by norm_num), sqrt_sq (exp_pos _).le, exp_neg]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  change _ ≤ |laplaceResidual _ i _ * sqrt (2 * exp (u i)) / (exp (u i) + exp (u i))|
  conv_rhs => rw [mul_div_assoc]
  rw [abs_mul, abs_of_pos (by positivity : 0 < sqrt _ / (_ + _)), hd, hr]
  have h2 : exp (-1) ≤ (sqrt 2)⁻¹ := by
    rw [exp_neg]; apply inv_anti₀ (by positivity)
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ exp (-(∑ j ∈ range i, logTanhKernel (u j - u i)) + (-1) + -(u i / 2)) := by
      apply exp_le_exp.mpr
      dsimp only [u]
      linarith
    _ ≤ _ := by rw [exp_add, exp_add, mul_assoc]; gcongr

private lemma reciprocal_root_sum (m : ℕ) :
    ∑ i ∈ range m, (rootIndex i)⁻¹ ≤ 2 * sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hsq := rootIndex_sq m
    have hprev := sq_sqrt (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
    have hstep : (rootIndex m)⁻¹ ≤ 2 * (rootIndex m - sqrt m) := by
      rw [← one_div, div_le_iff₀ (rootIndex_pos m)]
      nlinarith [sq_nonneg (rootIndex m - sqrt m)]
    change _ ≤ 2 * rootIndex m
    linarith

/-- Sharpening the interaction on each quantile by half of its missing endpoint
logarithm cancels the dilation of the sampling times by a factor of `2L`. -/
private lemma quantile_pivot {a L : ℝ} (ha : 0 < a) (ha2 : a ^ 2 = π ^ 2 / 2)
    (hL : 0 < L) (H : ℝ) (i : ℕ) :
    exp (-H + log (2 * L) / 2 + a * rootIndex i / 2 - 1 - a * L / 2 * (rootIndex i)⁻¹) ≤
      |laplaceMode (fun j => exp (gridLog H a j)) i (exp (gridLog H a i))| := by
  let r := rootIndex i
  have hr : 0 < r := rootIndex_pos _
  have hd := div_pos ha hr
  have h := sum_logTanhKernel_midpoint_le hd i _ (fun _ hk => quantile_gap ha H (i := i) hk)
  rw [sum_range_reflect (fun j => logTanhKernel (gridLog H a j - gridLog H a i))] at h
  have heq : π ^ 2 / 4 = (a / r) * (a * r / 2) := by field_simp; nlinarith
  rw [heq] at h
  have hb : ∑ j ∈ range i, logTanhKernel (gridLog H a j - gridLog H a i) ≤
      a * r / 2 - log (2 / (a / r)) / 2 := by
    apply le_of_mul_le_mul_left (a := a / r) _ hd
    linarith only [h]
  apply le_trans _ (quantile_pivot_bound ha H i _ hb)
  apply exp_le_exp.mpr
  have hlog := log_le_self (div_pos (mul_pos ha hL) hr).le
  have hsplit : log (2 * L) = log (2 / (a / r)) + log (a * L / r) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  dsimp only [gridLog]
  rw [hsplit]
  rw [div_eq_mul_inv (a * L) r] at hlog ⊢
  dsimp only [r] at *
  linarith

noncomputable def scale := sqrt (π ^ 2 / 2)

theorem scale_sq : scale ^ 2 = π ^ 2 / 2 := sq_sqrt (by positivity)

theorem one_le_scale : 1 ≤ scale := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  change 1 ^ 2 ≤ scale ^ 2
  nlinarith only [scale_sq, pi_gt_three, sq_nonneg (π - 3)]

noncomputable def count (L : ℝ) := ⌊(L / scale) ^ 2⌋₊

theorem count_le {L : ℝ} (hL : 0 ≤ L) : (count L : ℝ) ≤ L ^ 2 := by
  have ha := one_le_scale
  have hap : 0 < scale := by linarith
  exact (Nat.floor_le (sq_nonneg _)).trans (pow_le_pow_left₀ (div_nonneg hL hap.le)
    ((div_le_iff₀ hap).mpr (le_mul_of_one_le_right hL ha)) 2)

theorem gridLog_bounds {L : ℝ} (hL : 0 ≤ L) (H : ℝ) (i : Fin (count L)) :
    2 * H - 2 * L ≤ gridLog H scale i ∧ gridLog H scale i ≤ 2 * H := by
  have ha := one_le_scale
  have hap : 0 < scale := by linarith
  have hi : (i : ℝ) + 1 ≤ count L := by exact_mod_cast i.isLt
  change (i : ℝ) + 1 ≤ (⌊(L / scale) ^ 2⌋₊:ℝ) at hi
  have hs : rootIndex i ≤ L / scale := le_of_sq_le_sq
    (by linarith only [rootIndex_sq i, hi, Nat.floor_le (sq_nonneg (L / scale))])
    (div_nonneg hL hap.le)
  have h := (le_div_iff₀ hap).mp hs
  dsimp [gridLog]
  constructor <;> nlinarith [mul_pos hap (rootIndex_pos i)]

/-- The pivot product works for any log-time translation of the same quantiles. -/
theorem pivot_product {L : ℝ} (hL : max 2 scale ≤ L) (H : ℝ) :
    let m := count L
    let t := fun j => exp (gridLog H scale j)
    exp (m * (-H + log (2 * L) / 2) + L ^ 3 / scale ^ 2 / 3 - (4 + scale) * L ^ 2 + m / 2) ≤
      ∏ i : Fin m, |laplaceMode t i (t i)| := by
  let a := scale
  have ha1 : 1 ≤ a := one_le_scale
  have ha : 0 < a := by linarith
  have hL2 := (le_max_left ..).trans hL
  have hLa := (le_max_right ..).trans hL
  have hLpos : 0 < L := by linarith
  let B := L / a
  have hB : 1 ≤ B := (le_div_iff₀ ha).mpr (by linarith)
  have hBL : B ≤ L := (div_le_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_left ha1 hLpos.le])
  let m := ⌊B ^ 2⌋₊
  have hm : (m : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have hmL := hm.trans (pow_le_pow_left₀ (by linarith : 0 ≤ B) hBL 2)
  have hsq := sq_sqrt (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
  have hrL : sqrt m ≤ L := le_of_sq_le_sq (by linarith only [hsq, hmL]) hLpos.le
  have hrB : B - 1 ≤ sqrt m := by
    have hf : B ^ 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    by_contra! h
    nlinarith only [hf, hsq, mul_pos (by linarith : 0 < B - (sqrt m + 1))
      (by positivity : 0 < B + (sqrt m + 1)), sqrt_nonneg (m : ℝ)]
  let t := fun j : ℕ => exp (gridLog H a j)
  let w := fun i : ℕ => -H + log (2 * L) / 2 + a * rootIndex i / 2 - 1 - a * L / 2 * (rootIndex i)⁻¹
  have hw : exp (∑ i ∈ range m, w i) ≤ ∏ i : Fin m, |laplaceMode t i (t i)| := by
    rw [exp_sum, ← Fin.prod_univ_eq_prod_range]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun i _ => quantile_pivot ha scale_sq hLpos H i)
  apply le_trans _ hw
  apply exp_le_exp.mpr
  simp only [w, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_div, ← mul_sum]
  have hsum := mul_le_mul_of_nonneg_left (sum_sqrt_succ_lower m) ha.le
  have hinv := mul_le_mul_of_nonneg_left (reciprocal_root_sum m) (show 0 ≤ a * L / 2 by positivity)
  have hcube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ B - 1) hrB 3) ha.le
  have hfac : a * B = L := by dsimp [B]; field_simp
  have h3 : a * B ^ 3 = L ^ 3 / a ^ 2 := by dsimp [B]; field_simp
  have h2 : a * B ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hBL hLpos.le,
      congrArg (fun x => x * B) hfac]
  change (m : ℝ) * (-H + log (2 * L) / 2) + L ^ 3 / a ^ 2 / 3 - (4 + a) * L ^ 2 + m / 2 ≤ _
  dsimp only [rootIndex] at *
  nlinarith only [hsum, hinv, hcube, h3, h2, hmL, ha.le, hB,
    mul_nonneg ha.le (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hrL hLpos.le)),
    mul_nonneg ha.le (sub_nonneg.mpr hB),
    mul_nonneg ha.le (sub_nonneg.mpr (by nlinarith : 1 ≤ L ^ 2)),
    sq_nonneg L, hfac, hLpos.le]

end Erdos.Problem524.Quantile

namespace Erdos.Problem524

open Finset Real Quantile

/-- Deterministic mass quantiles in the original interval realize the shifted
cubic lower bound for the log determinant. -/
theorem cauchyPotentialWitness :
    ∃ K u₀ : ℝ, 0 < K ∧ 2 ≤ u₀ ∧ ∀ u ≥ u₀,
      ∃ (m : ℕ) (t : Fin m → ℝ), (∀ i, t i ∈ Set.Icc 0 u) ∧
        (u + log u) ^ 3 / (6 * π ^ 2) - K * u ^ 2 ≤ log (exp u • cauchyMatrix t).det := by
  have ha := one_le_scale
  have hap : 0 < scale := by linarith
  refine ⟨10 + scale, 2 * max 2 scale, by linarith, by linarith [le_max_left 2 scale], ?_⟩
  intro u hu
  let L := u / 2
  have hL : max 2 scale ≤ L := by dsimp [L]; linarith
  have hu2 : 2 ≤ u := by linarith [le_max_left 2 scale]
  have hup : 0 < u := by linarith
  let m := count L
  let x := gridLog L scale
  let t := fun i : Fin m => x i
  let a := fun i => exp (x i)
  refine ⟨m, t, fun i => ?_, ?_⟩
  · have h := gridLog_bounds (L := L) (by dsimp [L]; positivity) L i
    change 0 ≤ x i ∧ x i ≤ u
    dsimp only [x, L] at *
    constructor <;> linarith
  let b := (m : ℝ) * (-L + log (2 * L) / 2) + L ^ 3 / scale ^ 2 / 3 - (4 + scale) * L ^ 2 + m / 2
  have hp : exp b ≤ ∏ i : Fin m, |laplaceMode a i (a i)| := pivot_product hL L
  have hdet : (exp u • cauchyMatrix t).det =
      exp u ^ m * (∏ i : Fin m, |laplaceMode a i (a i)|) ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, ← abs_prod, sq_abs,
      ← laplace_grid_det a (fun _ => exp_pos _)]
    rfl
  rw [hdet, log_mul (by positivity) (pow_pos ((exp_pos _).trans_le hp) 2).ne', log_pow, log_exp,
    log_pow]
  have hb := log_le_log (exp_pos _) hp
  rw [log_exp] at hb
  let y := log u
  have hy : 0 ≤ y := log_nonneg (by linarith)
  have hyu : y ≤ u := log_le_self hup.le
  have hy2 : y ^ 2 ≤ 4 * u := by
    have hlog := log_le_self (sqrt_nonneg u)
    rw [log_sqrt hup.le] at hlog
    change y / 2 ≤ sqrt u at hlog
    nlinarith only [sq_sqrt hup.le, pow_le_pow_left₀ (by linarith only [hy]) hlog 2]
  have hR : 3 * u * y ^ 2 + y ^ 3 ≤ 16 * u ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hy2 hup.le,
      mul_le_mul_of_nonneg_right hyu (sq_nonneg y)]
  have hR' : (3 * u * y ^ 2 + y ^ 3) / (12 * scale ^ 2) ≤ 2 * u ^ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right (one_le_pow₀ ha (n := 2)) (sq_nonneg u)
    nlinarith only [hR, H, sq_nonneg u]
  have hfloor := Nat.lt_floor_add_one ((L / scale) ^ 2)
  change (L / scale) ^ 2 < (m : ℝ) + 1 at hfloor
  have hf := mul_le_mul_of_nonneg_right hfloor.le hy
  have hf' : u ^ 2 * y / (4 * scale ^ 2) ≤ m * y + y := by
    convert hf using 1
    · dsimp [L]; ring
    · ring
  have hsplit : (u + log u) ^ 3 / (6 * π ^ 2) =
      u ^ 3 / (12 * scale ^ 2) + u ^ 2 * y / (4 * scale ^ 2)
      + (3 * u * y ^ 2 + y ^ 3) / (12 * scale ^ 2) := by
    rw [show π ^ 2 = 2 * scale ^ 2 by linarith only [scale_sq]]
    dsimp [y]; ring
  rw [hsplit]
  change b ≤ _ at hb
  dsimp only [b, L] at hb
  rw [show 2 * (u / 2) = u by ring] at hb
  rw [show log u = y from rfl] at hb
  ring_nf at hb hf' hR' ⊢
  nlinarith only [hb, hf', hR', Nat.cast_nonneg (α := ℝ) m, hyu, hu2,
    mul_nonneg hup.le (sub_nonneg.mpr (by linarith : 1 ≤ u)), mul_nonneg hap.le (sq_nonneg u)]

end Erdos.Problem524
