module

public import Erdos.Problem524.DenseBlocks

/-!
# Erdos/Problem524/SparseBlocks.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Erdos.Problem1144
open scoped ENNReal

namespace Erdos.Problem524

theorem prefix_tail (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {w | u < polyMax (coefficients w) n} ≤ 8 * Real.exp (-u^2/(2*n)) := by
  apply (measureReal_mono _ (measure_ne_top _ _)).trans (poly_increment_window_tail 0 n hu)
  intro w hw
  have h := mt ((polyMax_le_iff _ _ _).2) (not_le_of_gt hw)
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨n,le_rfl,x,hx,by simpa [poly_zero] using hx'⟩

/-- Doubling a large degree changes the cube-root log-log scale by at most one. -/
theorem scale_le_add_one {m n : ℕ} (hm : 1 ≤ Real.log m) (hmn : m ≤ n)
    (hn : n ≤ 2 * m) : envelopeScale n ≤ envelopeScale m + 1 := by
  have hp : 0 < (m:ℝ) := by
    by_contra! h
    have : m = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    norm_num [this] at hm
  have hl : 1 ≤ Real.log n := hm.trans (Real.log_le_log hp (Nat.cast_le.2 hmn))
  have cube (k : ℕ) (hk : 1 ≤ Real.log k) : envelopeScale k ^ 3 = Real.log (Real.log k) := by
    unfold envelopeScale
    rw [← Real.rpow_mul_natCast (Real.log_nonneg hk)]
    norm_num
  have H := Real.log_le_log ((by linarith) : 0 < Real.log n)
    (show Real.log n ≤ 2*Real.log m by
      have H := Real.log_le_log (hp.trans_le (Nat.cast_le.2 hmn)) (Nat.cast_le.2 hn)
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hp.ne'] at H
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  rw [Real.log_mul (by norm_num) (by linarith)] at H
  have hpos : 0 ≤ envelopeScale m := Real.rpow_nonneg (Real.log_nonneg hm) _
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  nlinarith [cube n hl, cube m hm, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    sq_nonneg (envelopeScale m)]

theorem threshold_half_le {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 1 ≤ Real.log m)
    (hmn : m ≤ n) (hn : n ≤ 2 * m) :
    (Real.exp (-a)/2) * envelopeThreshold a m ≤ envelopeThreshold a n / 2 := by
  have he := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (scale_le_add_one hm hmn hn)
    (neg_nonpos.2 ha.le))
  rw [mul_add, mul_one, Real.exp_add] at he
  unfold envelopeThreshold
  nlinarith [mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.2 hmn)) he (by positivity)
    (Real.sqrt_nonneg _)]

/-- Integer powers of two with exponent j(1+ceil(j^δ)). This rounded schedule
has log-degree O(j^(1+δ)) and a multiplicative gap of at least 2^(j^δ). -/
private theorem sparse_schedule {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ → ℕ) (C : ℝ), StrictMono N ∧ 0 < C ∧
      (∀ j, 0 < N j ∧ 2*N j ≤ N (j+1)) ∧
      (∀ᶠ j : ℕ in atTop, Real.log (N (j+1)) ≤ C*(j:ℝ)^(1+δ) ∧
        (N j:ℝ) * Real.exp (Real.log 2 * (j:ℝ)^δ) ≤ N (j+1)) := by
  let A := fun j : ℕ => ⌈(j:ℝ)^δ⌉₊ + 1
  let N := fun j : ℕ => 2^(j*A j)
  let C := 6*(2:ℝ)^δ * Real.log 2
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have mono : Monotone A := fun j k hjk => Nat.succ_le_succ
    (Nat.ceil_le_ceil (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hjk) hδ.le))
  have gap (j : ℕ) : N j * 2^(A j) ≤ N (j+1) := by
    dsimp [N]
    rw [← pow_add, ← Nat.succ_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (mono (Nat.le_succ j)))
  have base (j : ℕ) : 0 < N j := pow_pos (by decide) _
  have double (j : ℕ) : 2*N j ≤ N (j+1) := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 2 ≤ 2^(A j) by
      apply Nat.le_pow (by simp [A]) )).trans (gap j)
  refine ⟨N,C,strictMono_nat_of_lt_succ (fun j => by have := base j; have := double j; omega),
    by dsimp [C]; positivity, fun j => ⟨base j,double j⟩,?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ : 0 < (j:ℝ) := by linarith
  have hs : 0 < ((j+1:ℕ):ℝ) := by positivity
  have hpow : ((j+1:ℕ):ℝ)^δ ≤ (2:ℝ)^δ*(j:ℝ)^δ := by
    rw [← Real.mul_rpow (by norm_num) hj₀.le]
    apply Real.rpow_le_rpow hs.le _ hδ.le
    push_cast
    linarith
  have hA : (A (j+1):ℝ) ≤ 3*((2:ℝ)^δ*(j:ℝ)^δ) := by
    have H := Nat.ceil_lt_add_one (Real.rpow_nonneg hs.le δ)
    have h₁ := Real.one_le_rpow (show 1 ≤ ((j+1:ℕ):ℝ) by push_cast; linarith) hδ.le
    dsimp [A]
    push_cast at *
    linarith
  constructor
  · dsimp [N,C]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
      Real.rpow_add hj₀, Real.rpow_one]
    have H := mul_le_mul (show ((j+1:ℕ):ℝ) ≤ 2*j by push_cast; linarith) hA
      (Nat.cast_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right H hL.le]
  · have H : Real.exp (Real.log 2 * (j:ℝ)^δ) ≤ (2:ℝ)^(A j) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
      dsimp [A]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (Nat.le_ceil ((j:ℝ)^δ)) hL.le]
    exact (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)).trans
      (by exact_mod_cast gap j)

/-- The schedule gap dominates the prefix even after paying the logarithmic
radius and a Gaussian tail at j standard deviations. -/
private theorem sparse_gap_budget {δ : ℝ} (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, (2*(j:ℝ)*(C*(j:ℝ)^(1+δ)))^2 ≤
      Real.exp (Real.log 2 * (j:ℝ)^δ) := by
  let v := (4+2*δ)/δ
  have hg := (tendsto_exp_mul_div_rpow_atTop v (Real.log 2) (Real.log_pos (by norm_num))).comp
    ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hg.eventually_ge_atTop (4*C^2), eventually_gt_atTop 0] with j h hj
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.2 hj
  change 4*C^2 ≤ Real.exp _ / ((j:ℝ)^δ)^v at h
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hj' _) _),
    ← Real.rpow_mul hj'.le, show δ*v = 4+2*δ by dsimp [v]; field_simp] at h
  apply le_of_eq_of_le _ h
  rw [show 4+2*δ = (2:ℕ)+(1+δ)*(2:ℕ) by push_cast; ring,
    Real.rpow_add hj' ((2:ℕ):ℝ) ((1+δ)*(2:ℕ)), Real.rpow_natCast, Real.rpow_mul_natCast hj'.le]
  ring

theorem sparse_block_estimate (law : SignSmallBallLogBounds) (a : ℝ) (ha : 0 < a)
    (hac : a < envelopeCritical) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      (∑' j, mu {w | polyMax (coefficients w) (N (j+1) - N j) ≤
        envelopeThreshold a (N (j+1)) / 2}) = ∞ ∧
      (∑' j, mu {w | envelopeThreshold a (N (j+1)) / 2 < polyMax (coefficients w) (N j)}) ≠ ∞ := by
  let β := envelopeExponent a
  have hβ : β < 1 := (envelopeExponent_strictMono hac).trans_eq envelopeExponent_critical
  have hβ' : 0 < β := by dsimp [β,envelopeExponent]; positivity
  let ε := (1-β)/2
  let p := β+ε
  have he : 0 < ε := by dsimp [ε]; linarith
  have hp : 0 < p := add_pos hβ' he
  have hp' : p < 1 := by dsimp [p,ε]; linarith
  let δ := (1/p-1)/2
  have hδ : 0 < δ := by dsimp [δ]; have := (lt_div_iff₀ hp).2 (by linarith : 1*p < 1); linarith
  have hcrit : (1+δ)*p < 1 := by dsimp [δ]; field_simp; nlinarith
  obtain ⟨N,C,hN,hC,hgap,hsched⟩ := sparse_schedule hδ
  let D := fun j => N (j+1)-N j
  have hD (j : ℕ) : N j ≤ D j := by dsimp [D]; have := (hgap j).2; omega
  have hDn (j : ℕ) : D j ≤ N (j+1) := Nat.sub_le ..
  have hnD (j : ℕ) : N (j+1) ≤ 2*D j := by dsimp [D]; have := (hgap j).2; omega
  have hDt : Tendsto D atTop atTop := tendsto_atTop_mono hD hN.tendsto_atTop
  have hNt := hN.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨N,hN,?_,?_⟩
  · by_contra hfin
    have hsum := ENNReal.summable_toReal hfin
    let K := C^(-p)
    have hK : 0 < K := Real.rpow_pos_of_pos hC _
    have hd := law a (Real.exp (-a)/2) ε ha (by positivity) he
    have hs : Summable (fun j : ℕ => (j:ℝ)^(-((1+δ)*p))) := by
      apply (hsum.mul_left K⁻¹).of_norm_bounded_eventually_nat
      filter_upwards [hsched, hDt.eventually hd, (hl.comp hDt).eventually_ge_atTop 1,
        eventually_gt_atTop 0] with j hsch hj hlarge hj₀
      have hm : 1 ≤ Real.log (D j) := hlarge
      have hlD := (Real.log_le_log (Nat.cast_pos.2 ((hgap j).1.trans_le (hD j)))
        (Nat.cast_le.2 (hDn j))).trans hsch.1
      have H := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm) hlD (neg_nonpos.2 hp.le)
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_neg] at H
      have hm' := (threshold_half_le ha hm (hDn j) (hnD j))
      have hsub : mu.real {w | polyMax (coefficients w) (D j) ≤
          Real.exp (-a)/2*envelopeThreshold a (D j)} ≤
          mu.real {w | polyMax (coefficients w) (D j) ≤ envelopeThreshold a (N (j+1))/2} :=
        measureReal_mono (fun _ hw => le_trans hw hm') (measure_ne_top _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← div_eq_inv_mul, le_div_iff₀ hK, mul_comm]
      exact H.trans (hj.1.trans hsub)
    exact (not_lt_of_ge (by linarith : -1 ≤ -((1+δ)*p))) (Real.summable_nat_rpow.1 hs)
  · apply tsum_measure_ne_top_of_summable_real
    apply (Real.summable_exp_neg_nat.mul_left 8).of_norm_bounded_eventually_nat
    filter_upwards [hsched, sparse_gap_budget C hδ, hNt.eventually
      (log_power_le_radius a (δ := 1) zero_lt_one), (hl.comp hNt).eventually_gt_atTop 0,
      eventually_ge_atTop 2] with j hsch hbig hr hlog hj
    let x : ℝ := N j
    let y : ℝ := N (j+1)
    let l := Real.log y
    have hx : 0 < x := Nat.cast_pos.2 (hgap j).1
    have hy : 0 < y := Nat.cast_pos.2 (hgap (j+1)).1
    have hlog' : 0 < l := hlog
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
    have hprod : 2*(j:ℝ)*l ≤ 2*j*(C*(j:ℝ)^(1+δ)) :=
      mul_le_mul_of_nonneg_left hsch.1 (by positivity)
    have hsq : (2*(j:ℝ)*l*Real.sqrt x)^2 ≤ y := by
      rw [mul_pow, Real.sq_sqrt hx.le]
      exact (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hprod 2).trans hbig) hx.le).trans
          (by simpa only [mul_comm] using hsch.2)
    have hroot := (sq_le_sq₀ (by positivity : 0 ≤ 2*(j:ℝ)*l*Real.sqrt x)
      (Real.sqrt_nonneg y)).1 (hsq.trans_eq (Real.sq_sqrt hy.le).symm)
    have hbound : j*Real.sqrt x ≤ envelopeThreshold a (N (j+1))/2 := by
      change l^(-(1:ℝ)) ≤ Real.exp (-a*envelopeScale (N (j+1))) at hr
      rw [Real.rpow_neg_one] at hr
      have h₁ : (j:ℝ)*Real.sqrt x ≤ Real.sqrt y / l / 2 := by
        apply (le_div_iff₀ (by norm_num)).2
        apply (le_div_iff₀ hlog').2
        linarith only [hroot]
      apply h₁.trans
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    apply (measureReal_mono (s₂ := {w | (j:ℝ)*Real.sqrt x < polyMax (coefficients w) (N j)})
      (fun _ hw => lt_of_le_of_lt hbound hw) (measure_ne_top _ _)).trans
    apply (prefix_tail (N j) (u := j*Real.sqrt x) (by positivity)).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (by norm_num)
    change -((j:ℝ)*Real.sqrt x)^2/(2*x) ≤ -j
    rw [mul_pow, Real.sq_sqrt hx.le, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hj') (Nat.cast_nonneg j)) hx.le]

end Erdos.Problem524
