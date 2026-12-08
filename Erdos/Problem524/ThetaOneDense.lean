module

public import Erdos.Problem524.ThetaOneTransfer
public import Erdos.Problem524.SparseBlocks

/-!
# Erdos/Problem524/ThetaOneDense.lean
-/

@[expose] public section

open MeasureTheory Filter Set Erdos.Problem1144
open scoped ENNReal

namespace Erdos.Problem524

private theorem logSeries : Summable (fun k : ℕ => 1/((k:ℝ)*(Real.log k)^2)) := by
  have L := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply summable_condensed_iff_of_eventually_nonneg
    (Eventually.of_forall (fun k => by positivity)) _ |>.mp
  · apply ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left ((Real.log 2)^2)⁻¹).congr
    intro k
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow]
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have h : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have h' : (k:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by push_cast; linarith
    have hp := Real.log_pos h
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul h'
      (pow_le_pow_left₀ hp.le (Real.log_le_log (by linarith) h') 2) (by positivity) (by positivity))

private theorem mesh_rounding {N : ℕ} {q : ℝ} (hq : 1 ≤ q) (hn : q ≤ N) :
    let H := ⌈(N:ℝ)/q⌉₊
    let J := ⌈q⌉₊
    0 < H ∧ N ≤ J*H ∧ (J:ℝ) ≤ 2*q ∧ (H:ℝ)*q ≤ 2*N := by
  have hq' : 0 < q := by linarith
  let H := ⌈(N:ℝ)/q⌉₊
  let J := ⌈q⌉₊
  have h₁ : (N:ℝ) ≤ H*q := (div_le_iff₀ hq').1 (Nat.le_ceil _)
  have h₂ := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg N) hq'.le)
  change (H:ℝ) < (N:ℝ)/q+1 at h₂
  refine ⟨Nat.cast_pos.1 ((div_pos (hq'.trans_le hn) hq').trans_le (Nat.le_ceil _)), ?_, ?_, ?_⟩
  · have hh : (N:ℝ) ≤ (J:ℝ)*H := h₁.trans (by
      simpa only [mul_comm] using
        (mul_le_mul_of_nonneg_left (Nat.le_ceil q) (Nat.cast_nonneg H (α := ℝ))))
    exact_mod_cast hh
  · linarith [Nat.ceil_lt_add_one hq'.le]
  · nlinarith only [hn, (le_div_iff₀ hq').1 (show (H:ℝ)-1 ≤ N/q by linarith)]

private theorem dense_real_budget {a c g : ℝ} (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) :
    ∀ᶠ s : ℝ in atTop,
      let D := 2*a+1
      D*s ≤ s^3 ∧ g*s^2 ≤ s^3 ∧
      12*s^3 ≤ c^2*Real.exp s ∧
      4*s^6 * Real.exp (D*s-g*s^2) ≤ 1 := by
  let D := 2*a+1
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop D, eventually_ge_atTop g,
    eventually_ge_atTop ((D+1)/g), (Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop (12/c^2),
    (Real.tendsto_exp_div_pow_atTop 6).eventually_ge_atTop 4] with s hs hD hsg hgs h₃ h₆
  have hp : 0 < s := by linarith
  have hsq : s^2 ≤ s^3 := by nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  refine ⟨(mul_le_mul_of_nonneg_right hD hp.le).trans (by nlinarith only [hsq]), ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hsg (sq_nonneg s)]
  · change 12/c^2 ≤ Real.exp s/s^3 at h₃
    exact (div_le_iff₀ (sq_pos_of_pos hc)).1 (by
      rw [mul_div_right_comm]
      simpa [mul_comm] using (le_div_iff₀ (pow_pos hp 3)).1 h₃) |>.trans_eq (mul_comm ..)
  · have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).1 hgs) hp.le
    have he : Real.exp (D*s-g*s^2) ≤ (Real.exp s)⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith only [h])
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*s^6)).trans
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (le_div_iff₀ (pow_pos hp 6)).1 h₆

set_option maxHeartbeats 0 in
-- The mesh geometry, increment estimate and series comparison share the rounded mesh.
/-- Critical dyadic block failures have finite total measure. -/
theorem thetaOne_dense {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (law : ∀ᶠ n : ℕ in atTop,
      mu.real {w | polyMax (coefficients w) n ≤ c * elementaryLowerScale n} ≤
        (Real.log n)⁻¹ * Real.exp (-γ * (envelopeCritical * envelopeScale n) ^ 2)) :
    (∑' k : ℕ, mu {w | ∃ n : ℕ, 2^k ≤ n ∧ n < 2^(k+1) ∧
      polyMax (coefficients w) n < (c / 3) * elementaryLowerScale n}) ≠ ∞ := by
  let a := envelopeCritical
  let g := γ*a^2
  -- The extra a² in the increment exponent makes u / elementaryLowerScale N tend to zero.
  let E := a+a^2
  let D := 2*E+1
  let d := c/3*Real.exp (-a)
  let L := Real.log 2
  have ha : 0 < a := envelopeCritical_pos
  have hE : 0 < E := by dsimp [E]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hL : 0 < L := Real.log_pos (by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (law.and (hlog.eventually_ge_atTop 1))
  apply tsum_measure_ne_top_of_summable_real
  apply (logSeries.mul_left (18/L)).of_norm_bounded_eventually_nat
  filter_upwards [ht.eventually_ge_atTop K, (envelopeScale_grows.comp ht).eventually
    (dense_real_budget hE hd hg), (envelopeScale_grows.comp ht).eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (-2*Real.log L), eventually_ge_atTop 2] with k hk hbud hs hll hk₂
  let N := 2^k
  let s := envelopeScale N
  let q := Real.exp (D*s)
  let H := ⌈(N:ℝ)/q⌉₊
  let J := ⌈q⌉₊
  let u := d*Real.sqrt N*Real.exp (-E*s)
  have hN : 0 < N := pow_pos (by decide) _
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hk' : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlk := Real.log_pos hk'
  change K ≤ N at hk
  change 1 ≤ s at hs
  change D*s ≤ s^3 ∧ g*s^2 ≤ s^3 ∧ 12*s^3 ≤ d^2*Real.exp s ∧ _ at hbud
  have hlN : Real.log N = (k:ℝ)*L := by simp [N,L,Real.log_pow]
  change -2*Real.log L ≤ Real.log k at hll
  have hl : 1 ≤ Real.log N := (hK N hk).2
  have cub : s^3 = Real.log (Real.log N) := envelopeScale_cube (Real.log_nonneg hl)
  have hex : Real.exp (s^3) = Real.log N := by rw [cub, Real.exp_log (by linarith)]
  have hq : 1 ≤ q := Real.one_le_exp (mul_nonneg (by dsimp [D]; positivity) (by linarith))
  have hqN : q ≤ N := (Real.exp_le_exp.mpr hbud.1).trans (hex.le.trans
    (by linarith [Real.log_le_sub_one_of_pos hN']))
  obtain ⟨hH,hcover,hJ,hsize⟩ := mesh_rounding hq hqN
  let p := Real.exp (-s^3-g*s^2)
  have hp : p = (Real.log N)⁻¹ * Real.exp (-g*s^2) := by
    dsimp only [p]
    rw [← hex, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have point (i : ℕ) : mu.real {w | polyMax (coefficients w) (N+i*H) ≤
      c*elementaryLowerScale (N+i*H)} ≤ p := by
    let m := N+i*H
    have hm : N ≤ m := Nat.le_add_right ..
    apply ((hK m (hk.trans hm)).1).trans
    rw [hp]
    apply mul_le_mul (inv_anti₀ (by linarith) (Real.log_le_log hN' (Nat.cast_le.2 hm))) _
      (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.2
    have Hs := pow_le_pow_left₀ (by linarith : 0 ≤ s) (envelopeScale_mono_of_log hl hm) 2
    dsimp only [g,a]
    nlinarith only [mul_le_mul_of_nonneg_left Hs hg.le]
  have uniform (i n : ℕ) (hmn : N+i*H ≤ n) (hn : n < 2*N) :
      c/3*elementaryLowerScale n+u ≤ c*elementaryLowerScale (N+i*H) := by
    let m := N+i*H
    have hm : N ≤ m := Nat.le_add_right ..
    have hlm := (hK m (hk.trans hm)).2
    have hsm := scale_le_add_one hl hm (hmn.trans hn.le)
    have hsn := envelopeScale_mono_of_log hlm hmn
    have hrad := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hsn (neg_nonpos.mpr ha.le))
    have hrad' := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hsm (neg_nonpos.mpr ha.le))
    rw [mul_add, mul_one, Real.exp_add] at hrad'
    have h₁ := Real.sqrt_le_sqrt (Nat.cast_le.2 hm : (N:ℝ) ≤ m)
    have h₂ : Real.sqrt (n:ℝ) ≤ 2*Real.sqrt (m:ℝ) := by
      have hle : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show n ≤ 2*m by omega)
      nlinarith only [hle, Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sqrt_nonneg (m:ℝ), Real.sqrt_nonneg (n:ℝ)]
    have e₁ := mul_le_mul h₁ hrad' (by positivity) (Real.sqrt_nonneg _)
    have e₂ := mul_le_mul h₂ hrad (by positivity) (by positivity)
    have hsmall : Real.exp (-E*s) ≤ Real.exp (-a*s) := Real.exp_le_exp.2 (by
      dsimp only [E]; nlinarith only [mul_nonneg (sq_nonneg a) (by linarith only [hs] : 0 ≤ s)])
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall
      (by positivity : 0 ≤ d*Real.sqrt N)))
    change c/3*(Real.sqrt n*_) + d*Real.sqrt N*Real.exp (-a*s) ≤ c*(Real.sqrt m*_)
    dsimp only [d]
    linarith only [mul_le_mul_of_nonneg_left e₁ hc.le, mul_le_mul_of_nonneg_left e₂ hc.le]
  -- Even after counting the mesh, the increment contribution is O(k⁻²).
  have tail : Real.exp (-u^2/(2*H)) ≤ Real.exp (-3*s^3) := by
    have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
    have heq : q*(Real.exp (-E*s))^2 = Real.exp s := by
      dsimp only [q,D]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h₁ := mul_le_mul_of_nonneg_right hsize (show 0 ≤ d^2*(Real.exp (-E*s))^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hbud.2.2.1 hH'.le
    rw [← heq] at h₂
    apply Real.exp_le_exp.2
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*H)).2
    dsimp only [u]; rw [mul_pow,mul_pow,Real.sq_sqrt hN'.le]
    linarith only [h₁,h₂]
  have inc : Real.exp (-u^2/(2*H)) ≤ p := by
    apply tail.trans (Real.exp_le_exp.2 _)
    linarith only [hbud.2.1, pow_nonneg (by linarith only [hs] : 0 ≤ s) 3]
  have prob := dense_window_union hH hcover (b := fun n => c/3*elementaryLowerScale n)
    (v := fun m => c*elementaryLowerScale m) (u := u) (by dsimp [u]; positivity)
    (fun i _ => uniform i) (fun i _ => point i)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  simp only [pow_succ,mul_comm (2^k) 2]
  apply prob.trans
  have total := mul_le_mul hJ (show p+8*Real.exp (-u^2/(2*H)) ≤ 9*p by linarith only [inc])
    (by dsimp [p]; positivity) (by positivity)
  apply total.trans
  have hlogk : Real.log k ≤ 2*s^3 := by
    rw [cub,hlN,Real.log_mul (by linarith) hL.ne']; linarith only [hll]
  have hl2 : (Real.log k)^2 ≤ 4*s^6 := by
    nlinarith only [pow_le_pow_left₀ hlk.le hlogk 2]
  have hgain := (mul_le_mul_of_nonneg_right hl2 (Real.exp_pos (D*s-g*s^2)).le).trans hbud.2.2.2
  rw [hp,hlN]
  dsimp only [q]
  rw [show 2*Real.exp (D*s)*(9*((k*L)⁻¹*Real.exp (-g*s^2))) =
    18*Real.exp (D*s-g*s^2)/((k:ℝ)*L) by rw [sub_eq_add_neg,Real.exp_add,neg_mul]; ring]
  generalize Real.exp (D*s-g*s^2) = z at hgain ⊢
  field_simp [show (0:ℝ)<k by linarith, hL,hlk]
  nlinarith only [hgain]

end Erdos.Problem524
