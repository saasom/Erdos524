module

public import Erdos.Problem524.Basic
public import Erdos.Problem524.BinaryDigits

/-!
# Erdos/Problem524/UpperEnvelope.lean
-/

@[expose] public section

open MeasureTheory Filter Set Erdos.Problem1144

namespace Erdos.Problem524

noncomputable def polyMax (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x => |poly a n x|) '' Icc (-1) 1)

noncomputable def lilScale (n : ℕ) : ℝ := Real.sqrt (((2 : ℕ) : ℝ) * n * Real.log (Real.log n))

private theorem scale_grows : Tendsto lilScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

private theorem endpoint_le (a : ℕ → ℝ) (n : ℕ) : |partialSum a n| ≤ polyMax a n := by
  rw [← poly_one_eq_partialSum]
  apply le_csSup (isCompact_Icc.bddAbove_image (f := fun x => |poly a n x|) ?_)
  · exact ⟨1, by norm_num, rfl⟩
  · unfold poly
    fun_prop

/-- The usual two-sided scalar random-walk LIL, in eventual/frequent form. -/
def WalkLIL (a : ℕ → ℝ) : Prop :=
  (∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, |partialSum a n| ≤ c * lilScale n) ∧
  (∀ c : ℝ, c < 1 → ∃ᶠ n in atTop, c * lilScale n ≤ |partialSum a n|)

private theorem running_bound (a : ℕ → ℝ) {c : ℝ} (hc : 1 < c)
    (h : ∀ᶠ n in atTop, |partialSum a n| ≤ c * lilScale n) :
    ∀ᶠ n in atTop, ∀ m ≤ n, |partialSum a m| ≤ c * lilScale n := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (h.and ((hlog.eventually_ge_atTop 1).and (eventually_ge_atTop 1)))
  let B := ∑ m ∈ Finset.range K, |partialSum a m|
  filter_upwards [(scale_grows.const_mul_atTop (by linarith : 0 < c)).eventually_ge_atTop B]
    with n hn
  intro m hmn
  by_cases hm : K ≤ m
  · obtain ⟨hbound,hl,hpos⟩ := hK m hm
    have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hle : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hlo := Real.log_le_log hmp hle
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (by gcongr : 2*(m:ℝ) ≤ 2*n)
      (Real.log_le_log (by linarith) hlo) (Real.log_nonneg hl) (by positivity)
  · exact (Finset.single_le_sum (fun i (_ : i ∈ Finset.range K) => abs_nonneg (partialSum a i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hm))).trans hn

theorem upperEnvelope_of_walkLIL (a : ℕ → ℝ) (h : WalkLIL a)
    (ha : WalkLIL (fun k => (-1 : ℝ) ^ k * a k)) :
    limsup (fun n => polyMax a n / lilScale n) atTop = 1 := by
  have upper (c : ℝ) (hc : 1 < c) :
      ∀ᶠ n in atTop, polyMax a n / lilScale n ≤ c := by
    filter_upwards [running_bound a hc (h.1 c hc), running_bound _ hc (ha.1 c hc),
      scale_grows.eventually_gt_atTop 0] with n hn hna hp
    apply (div_le_iff₀ hp).mpr
    apply csSup_le
    · exact ⟨_, ⟨1, by norm_num, rfl⟩⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact abs_poly_le_of_two_partial_bounds a n hx.1 hx.2 hn hna
  apply le_antisymm
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨d,hd,hdc⟩ := exists_between hc
    exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n =>
      div_nonneg ((abs_nonneg _).trans (endpoint_le a n)) (Real.sqrt_nonneg _))
      (upper d hd)).trans_lt hdc
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨d,hcd,hd⟩ := exists_between hc
    apply hcd.trans_le
    apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le (upper 2 (by norm_num)))
    exact ((h.2 d hd).and_eventually (scale_grows.eventually_gt_atTop 0)).mono fun n hh =>
      (le_div_iff₀ hh.2).mpr (hh.1.trans (endpoint_le a n))

/-- Exponent 1 uses coordinate 0, the first binary digit. -/
def coefficients (w : Omega) (k : ℕ) : ℝ := if k = 0 then 0 else eps w (k-1)

/-- The sole stochastic premise is the ordinary scalar walk LIL on fair coins. -/
theorem binary_upperEnvelope_of_walkLIL (h : ∀ᵐ w ∂mu, WalkLIL (coefficients w)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 := by
  let mask := fun j : ℕ => decide (Odd (j+1))
  apply measurePreserving_binaryCode.quasiMeasurePreserving.ae (p := fun w =>
    limsup (fun n => polyMax (coefficients w) n / lilScale n) atTop = 1)
  filter_upwards [h, (measurePreserving_flipMask mask).quasiMeasurePreserving.ae h] with w hw hf
  apply upperEnvelope_of_walkLIL _ hw
  convert hf using 1
  funext k
  cases k with
  | zero => simp [coefficients]
  | succ k => simp [coefficients, mask, eps_alternatingFlip]

end Erdos.Problem524
