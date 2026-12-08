module

public import Erdos.Problem524.MaximalIncrements
public import Erdos.Problem524.SingleDegreeTransfer
public import Mathlib.Analysis.PSeries

/-!
# Erdos/Problem524/DenseBlocks.lean
-/

@[expose] public section

open MeasureTheory Filter Set Erdos.Problem1144
open scoped ENNReal

namespace Erdos.Problem524

theorem envelopeExponent_strictMono : StrictMono envelopeExponent := by
  intro a b hab
  unfold envelopeExponent
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Odd.strictMono_pow (by decide : Odd 3) hab)
    (by norm_num)) (by positivity)

theorem envelopeScale_mono_of_log {m n : ℕ} (hm : 1 ≤ Real.log m) (hmn : m ≤ n) :
    envelopeScale m ≤ envelopeScale n := by
  have hp : 0 < (m:ℝ) := by
    by_contra! h
    have : m = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    norm_num [this] at hm
  apply Real.rpow_le_rpow (Real.log_nonneg hm) _ (by norm_num)
  exact Real.log_le_log (by linarith) (Real.log_le_log hp (Nat.cast_le.2 hmn))

/-- A separated logarithmic radius dominates every negative power of log n. -/
theorem log_power_le_radius (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^(-δ) ≤ Real.exp (-a*envelopeScale n) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_gt_atTop 1, envelopeScale_grows.eventually_ge_atTop 1,
    envelopeScale_grows.eventually_ge_atTop (a/δ)] with n hn h₁ h₂
  have hcube : envelopeScale n ^ 3 = Real.log (Real.log n) := by
    unfold envelopeScale
    rw [← Real.rpow_mul_natCast (Real.log_nonneg hn.le)]
    norm_num
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp, ← hcube]
  have hs : 0 ≤ envelopeScale n := by linarith
  have A := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).1 h₂) hs
  nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg (envelopeScale n))) (sub_nonneg.2 h₁)]

theorem dense_window_union {N H J : ℕ} (hH : 0 < H) (hcover : N ≤ J * H)
    {b v : ℕ → ℝ} {u p : ℝ} (hu : 0 ≤ u)
    (hm : ∀ i < J, ∀ n, N + i * H ≤ n → n < 2 * N →
      b n + u ≤ v (N + i * H))
    (hpoint : ∀ i < J, mu.real {w | polyMax (coefficients w) (N + i * H) ≤
      v (N + i * H)} ≤ p) :
    mu.real {w | ∃ n : ℕ, N ≤ n ∧ n < 2 * N ∧ polyMax (coefficients w) n < b n} ≤
      J*(p+8*Real.exp (-u^2/(2*H))) := by
  let Z := fun m => {w | polyMax (coefficients w) m ≤ v m}
  let E := fun m => {w | ∃ h ≤ H, ∃ x ∈ Icc (-1:ℝ) 1,
    u < |poly (coefficients w) (m+h) x - poly (coefficients w) m x|}
  let B := fun i => Z (N + i * H) ∪ E (N + i * H)
  apply (measureReal_mono (s₂ := ⋃ i ∈ Finset.range J, B i) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le ..).trans ?_)
  · rintro w ⟨n,hn,hn',hw⟩
    let i := (n-N)/H
    let m := N + i * H
    let h := (n-N)%H
    have hi : i < J := (Nat.div_lt_iff_lt_mul hH).2 (by omega)
    have he : m+h = n := by
      dsimp [m,i,h]
      have := Nat.mod_add_div (n-N) H
      rw [Nat.mul_comm H] at this
      omega
    refine mem_iUnion₂.2 ⟨i,Finset.mem_range.2 hi,?_⟩
    apply or_iff_not_imp_right.2
    intro hgood
    apply (polyMax_le_iff ..).2
    intro x hx
    have inc : |poly (coefficients w) m x - poly (coefficients w) n x| ≤ u := by
      rw [abs_sub_comm, ← he]
      exact le_of_not_gt fun hh => hgood ⟨h,(Nat.mod_lt _ hH).le,x,hx,hh⟩
    exact ((sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans inc)).trans
      (by linarith [abs_poly_le_polyMax (coefficients w) n hx,
        hm i hi n (show m ≤ n by omega) hn']))
  · calc
      _ ≤ ∑ _i ∈ Finset.range J, (p+8*Real.exp (-u^2/(2*H))) :=
        Finset.sum_le_sum fun i hi => (measureReal_union_le ..).trans
          (add_le_add (hpoint i (Finset.mem_range.1 hi)) (poly_increment_window_tail _ H hu))
      _ = _ := by simp; ring

/-- Finite real measure sums can be checked by ordinary summability of their real values. -/
theorem tsum_measure_ne_top_of_summable_real (E : ℕ → Set Omega)
    (hs : Summable fun j => mu.real (E j)) : (∑' j, mu (E j)) ≠ ∞ := by
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hs.tsum_ofReal_ne_top

/-- Dyadic blocks of degrees have summably small exclusion failures above the
critical exponent. The polynomial mesh count spends part of the exponent slack. -/
theorem dense_block_estimate (law : SignSmallBallLogBounds) (a : ℝ) (ha : envelopeCritical < a) :
    (∑' k : ℕ, mu {w | ∃ n : ℕ, 2^k ≤ n ∧ n < 2^(k+1) ∧
      polyMax (coefficients w) n < envelopeThreshold a n}) ≠ ∞ := by
  have hβ := envelopeExponent_strictMono ha
  rw [envelopeExponent_critical] at hβ
  let δ := (envelopeExponent a-1)/4
  let p := envelopeExponent a-δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hp : 1 < p := by dsimp [p,δ]; linarith
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let A := L^(-p)
  have hA : 0 < A := Real.rpow_pos_of_pos hL _
  have hsum : Summable (fun k : ℕ => 2*(A+8)*(k:ℝ)^(δ-p)) :=
    (Real.summable_nat_rpow.2 (by dsimp [δ,p]; linarith : δ-p < -1)).mul_left _
  apply tsum_measure_ne_top_of_summable_real
  apply hsum.of_norm_bounded_eventually_nat
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((law a 3 δ (envelopeCritical_pos.trans ha)
    (by norm_num) hδ).and ((log_power_le_radius a (show 0 < δ/8 by positivity)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1)))
  have growth := ((tendsto_exp_mul_div_rpow_atTop δ L hL).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have tail := (isLittleO_log_rpow_atTop (show 0 < δ/2 by positivity)).bound
    (show 0 < 1/(4*p) by positivity)
  filter_upwards [growth, tendsto_natCast_atTop_atTop.eventually tail, eventually_ge_atTop 2,
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).eventually_ge_atTop K]
    with k hg he hk hkK
  let N := 2^k
  have hN : 0 < N := pow_pos (by decide) k
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk₀ : (0:ℝ) < k := by linarith
  let q := (k:ℝ)^δ
  let H := ⌈(N:ℝ)/q⌉₊
  let J := ⌈q⌉₊
  let u := Real.sqrt N * (k:ℝ)^(-δ/4)
  have hq : 1 ≤ q := Real.one_le_rpow hk' hδ.le
  have hq' : 0 < q := by linarith
  have hlogN : Real.log N = (k:ℝ)*L := by simp [N,L,Real.log_pow]
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.2 hN
  change 1 ≤ Real.exp (L*k)/q at hg
  rw [mul_comm L, ← hlogN, Real.exp_log hN', le_div_iff₀ hq', one_mul] at hg
  have hH₁ := Nat.le_ceil ((N:ℝ)/q)
  have hH₂ := (Nat.ceil_lt_add_one (div_nonneg hN'.le hq'.le)).le
  change (N:ℝ)/q ≤ H at hH₁
  change (H:ℝ) ≤ (N:ℝ)/q+1 at hH₂
  have hH₀ : 0 < H := Nat.cast_pos.1 ((div_pos hN' hq').trans_le hH₁)
  have hcover : N ≤ J*H := by
    have xx := mul_le_mul_of_nonneg_right (Nat.le_ceil q) (Nat.cast_nonneg H (α := ℝ))
    exact_mod_cast (by linarith [(div_le_iff₀ hq').1 hH₁] : (N:ℝ) ≤ (J:ℝ)*H)
  have count : (J:ℝ) ≤ 2*q := by dsimp [J]; linarith [Nat.ceil_lt_add_one hq'.le]
  have hsize : (H:ℝ)*q ≤ 2*N := by
    nlinarith [(le_div_iff₀ hq').1 (show (H:ℝ)-1 ≤ N/q by linarith)]
  have point (i : ℕ) : mu.real {w | polyMax (coefficients w) (N + i * H) ≤
      3 * envelopeThreshold a (N + i * H)} ≤ A*(k:ℝ)^(-p) := by
    have h := (hK (N + i * H) (by change K ≤ N at hkK; omega)).1.2
    apply h.trans
    change (Real.log (N + i * H:ℕ))^(-p) ≤ _
    have lb := Real.log_le_log hN' (Nat.cast_le.2 (Nat.le_add_right N (i*H)))
    rw [hlogN] at lb
    rw [show A*(k:ℝ)^(-p) = ((k:ℝ)*L)^(-p) by rw [Real.mul_rpow hk₀.le hL.le]; dsimp [A]; ring]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hk₀ hL) lb (by linarith)
  have uniform (i : ℕ) (n : ℕ) (hmn : N + i * H ≤ n) (hn : n < 2 * N) :
      envelopeThreshold a n + u ≤ 3 * envelopeThreshold a (N + i * H) := by
    let m := N + i * H
    have hm : N ≤ m := Nat.le_add_right _ _
    have large := hK m (by change K ≤ N at hkK; omega)
    have hmpos := Nat.cast_pos (α := ℝ) |>.2 (hN.trans_le hm)
    have hlim : Real.log m ≤ (k:ℝ)^2 := by
      have hh := Real.log_le_log hmpos (Nat.cast_le.2 (hmn.trans hn.le))
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN'.ne', hlogN] at hh
      have hL₁ : L ≤ 1 :=
         (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
      have hk₂ : 2 ≤ (k:ℝ) := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_left hL₁ hk₀.le,
        mul_nonneg (sub_nonneg.2 hk₂) (sub_nonneg.2 hk')]
    have hu : u ≤ envelopeThreshold a m := by
      apply mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.2 hm)) _ (Real.rpow_pos_of_pos hk₀ _).le
        (Real.sqrt_nonneg _)
      apply le_trans _ large.2.1
      have ee := Real.rpow_le_rpow_of_nonpos
        (show 0 < Real.log m from zero_lt_one.trans_le large.2.2)
        hlim (show -(δ/8) ≤ 0 by linarith)
      rw [← Real.rpow_natCast_mul hk₀.le] at ee
      convert ee using 2
      norm_num
      ring
    have hrad := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
      (envelopeScale_mono_of_log large.2.2 hmn) (neg_nonpos.2 (envelopeCritical_pos.trans ha).le))
    have hs : Real.sqrt n ≤ 2*Real.sqrt m := by
      have hle : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show n ≤ 2*m by omega)
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hmpos.le, Real.sqrt_nonneg (m:ℝ)]
    have hh := mul_le_mul hs hrad (Real.exp_pos _).le (by positivity)
    dsimp [envelopeThreshold] at hu ⊢
    linarith only [hu,hh]
  have prob := dense_window_union hH₀ hcover (b := envelopeThreshold a)
    (v := fun n => 3 * envelopeThreshold a n) (u := u) (p := A*(k:ℝ)^(-p))
    (by dsimp [u]; positivity) (fun i _ => uniform i) (fun i _ => point i)
  have htail : Real.exp (-u^2/(2*H)) ≤ (k:ℝ)^(-p) := by
    rw [Real.rpow_def_of_pos hk₀, Real.exp_le_exp]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*H)).2
    have hlog : Real.log k ≤ 1/(4*p)*(k:ℝ)^(δ/2) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hk'),
        abs_of_nonneg (Real.rpow_nonneg hk₀.le _)] using he
    have hl : 4*p*Real.log k ≤ (k:ℝ)^(δ/2) := by
      rw [one_div, ← div_eq_inv_mul] at hlog
      linarith [(le_div_iff₀ (by positivity : 0 < 4*p)).1 hlog]
    have hinv : ((k:ℝ)^(-δ/4))^2*q*(k:ℝ)^(δ/2) = q := by
      rw [← Real.rpow_mul_natCast hk₀.le, mul_right_comm, ← Real.rpow_add hk₀]
      norm_num
      ring_nf
      simp
    have hrel : ((k:ℝ)^(-δ/4))^2*(k:ℝ)^(δ/2) = 1 := by
      apply (mul_right_inj' hq'.ne').1
      linarith only [hinv]
    have hprod : (k:ℝ)^(δ/2)*(k:ℝ)^(δ/2) = q := by
      rw [← Real.rpow_add hk₀]; congr 1; ring
    have heq : u^2 = (N:ℝ)*((k:ℝ)^(-δ/4))^2 := by dsimp [u]; rw [mul_pow, Real.sq_sqrt hN'.le]
    rw [heq]
    have haux := mul_le_mul_of_nonneg_right hsize (sq_nonneg ((k:ℝ)^(-δ/4)))
    have hcancel : q*((k:ℝ)^(-δ/4))^2 = (k:ℝ)^(δ/2) := by
      rw [← hprod]; linear_combination (k:ℝ)^(δ/2)*hrel
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg H (α := ℝ)),
      show (H:ℝ)*(k:ℝ)^(δ/2) ≤ 2*N*((k:ℝ)^(-δ/4))^2 by
        rw [← hcancel, ← mul_assoc]; exact haux]
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  simp only [pow_succ, mul_comm (2^k) 2]
  apply prob.trans
  rw [show (k:ℝ)^(δ-p) = q*(k:ℝ)^(-p) by rw [sub_eq_add_neg,Real.rpow_add hk₀]]
  linarith only [mul_le_mul count (show A*(k:ℝ)^(-p)+8*Real.exp (-u^2/(2*H)) ≤
    (A+8)*(k:ℝ)^(-p) by linarith only [htail]) (by positivity) (by positivity)]

end Erdos.Problem524
