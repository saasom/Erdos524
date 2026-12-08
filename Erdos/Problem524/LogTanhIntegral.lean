module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Erdos/Problem524/LogTanhIntegral.lean
-/

@[expose] public section

open MeasureTheory Set Finset Real

namespace Erdos.Problem524

/-- Cauchy determinant interaction in logarithmic coordinates. Its value at the
origin uses Lean's convention for the real logarithm. -/
noncomputable def logTanhKernel (v : ℝ) : ℝ := -log |tanh (v / 2)|

theorem hasSum_oddBasel :
    HasSum (fun k : ℕ => 2 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 4) := by
  let f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2
  have he : HasSum (fun k => f (2 * k)) (π ^ 2 / 6 / 4) := by
    apply (hasSum_zeta_two.div_const 4).congr_fun
    intro k
    simp [f, mul_pow]
    ring
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hasSum_zeta_two.summable.comp_injective (i := fun k => 2 * k + 1) (by
      intro a b h
      dsimp at h
      omega)
  have h := tsum_even_add_odd he.summable ho
  rw [he.tsum_eq, show ∑' k, f k = _ from hasSum_zeta_two.tsum_eq] at h
  convert ho.hasSum.mul_left 2 using 1
  · ext k
    simp [f, div_eq_mul_inv]
  · linarith

private def oddRate (k : ℕ) : ℝ := 2 * (k : ℝ) + 1

private theorem oddRate_pos (k : ℕ) : 0 < oddRate k := by unfold oddRate; positivity

private noncomputable def term (k : ℕ) (v : ℝ) :=
  2 / oddRate k * exp (-oddRate k * v)

private theorem term_hasSum {v : ℝ} (hv : 0 < v) :
    HasSum (fun k => term k v) (logTanhKernel v) := by
  have hx : exp (-v) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht : tanh (v / 2) = (1 - exp (-v)) / (1 + exp (-v)) := by
    rw [tanh_eq]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    have h : exp (v / 2) * exp (-v) = exp (-(v / 2)) := by rw [← exp_add]; ring_nf
    nlinarith
  rw [logTanhKernel, ht, abs_of_pos (div_pos (sub_pos.mpr hx) (by positivity)),
    log_div (by linarith) (by positivity), neg_sub]
  apply (hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos (exp_pos _)] :
    |exp (-v)| < 1)).congr_fun
  intro k
  rw [← exp_nat_mul]
  simp only [term, oddRate, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, mul_neg, neg_mul, one_mul]

/-- Odd exponential expansion at strictly positive separation. -/
theorem hasSum_logTanhKernel {v : ℝ} (hv : 0 < v) :
    HasSum (fun k : ℕ => 2 / (2 * (k : ℝ) + 1) * exp (-(2 * (k : ℝ) + 1) * v))
      (logTanhKernel v) := term_hasSum hv

theorem integral_logTanhKernel_Ioi :
    ∫ v in Ioi (0 : ℝ), logTanhKernel v = π ^ 2 / 4 := by
  have hI k : IntegrableOn (term k) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (oddRate_pos k)) 0).const_mul _
  have he k : ∫ v in Ioi (0 : ℝ), term k v = 2 / (2 * (k : ℝ) + 1) ^ 2 := by
    unfold term
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (oddRate_pos k))]
    simp only [mul_zero, exp_zero, div_neg, neg_div, neg_neg, oddRate]
    field_simp
  have hn k (x : ℝ) : 0 ≤ term k x := by
    unfold term oddRate
    positivity
  have hnorm : Summable fun k => ∫ v in Ioi (0 : ℝ), ‖term k v‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _ _), he] using
      (show Summable fun k : ℕ => 2 / (2 * (k : ℝ) + 1) ^ 2 from hasSum_oddBasel.summable)
  calc
    _ = ∫ v in Ioi (0 : ℝ), ∑' k, term k v := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      exact (term_hasSum hv).tsum_eq.symm
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hI hnorm]
      simpa only [he] using hasSum_oddBasel.tsum_eq

theorem integral_logTanhKernel : ∫ v, logTanhKernel v = π ^ 2 / 2 := by
  have hneg v : logTanhKernel (-v) = logTanhKernel v := by
    simp [logTanhKernel, neg_div, tanh_neg]
  have h := integral_comp_neg_Ioi 0 logTanhKernel
  simp only [hneg, neg_zero, integral_logTanhKernel_Ioi] at h
  have hn : π ^ 2 / 4 ≠ 0 := by positivity
  have hi : Integrable logTanhKernel := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ)), integrableOn_union, compl_Ioi]
    exact ⟨by_contra fun h' => hn (integral_logTanhKernel_Ioi.symm.trans (integral_undef h')),
      by_contra fun h' => hn (h.trans (integral_undef h'))⟩
  have hu := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi, integral_logTanhKernel_Ioi, ← h] at hu
  linarith

theorem logTanhKernel_antitone : AntitoneOn logTanhKernel (Ioi 0) := by
  intro x hx y hy h
  apply hasSum_le _ (term_hasSum hy) (term_hasSum hx)
  intro k
  unfold term
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (oddRate_pos _).le)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (oddRate_pos _).le))

/-- Right-endpoint comparison for nodes separated from the pivot by at least
one, two, ..., mesh widths. The singular endpoint has measure zero. -/
theorem sum_logTanhKernel_le {d : ℝ} (hd : 0 < d) (m : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j < m, (j + 1 : ℝ) * d ≤ v j) :
    d * ∑ j ∈ range m, logTanhKernel (v j) ≤ π ^ 2 / 4 := by
  have hi : Integrable logTanhKernel := by
    by_contra h
    have hz := (integral_undef h).symm.trans integral_logTanhKernel
    linarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]
  have hs (k : ℕ) : d * ∑ j ∈ range k, logTanhKernel ((j + 1 : ℝ) * d) ≤
      ∫ x in 0..(k : ℝ) * d, logTanhKernel x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (k : ℝ) * d ≤ (k + 1 : ℝ) * d := by linarith
      have ha := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hk
        (f := fun _ => logTanhKernel ((k + 1 : ℝ) * d))
        intervalIntegrable_const hi.intervalIntegrable (fun x hx =>
          logTanhKernel_antitone (lt_of_le_of_lt (by positivity) hx.1)
            (show 0 < (k + 1 : ℝ) * d by positivity) hx.2.le)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (k + 1 : ℝ) * d - k * d = d by ring] at ha
      rw [sum_range_succ, mul_add, Nat.cast_succ,
        ← intervalIntegral.integral_add_adjacent_intervals
          (b := (k : ℝ) * d) hi.intervalIntegrable hi.intervalIntegrable]
      exact add_le_add ih ha
  calc
    _ ≤ d * ∑ j ∈ range m, logTanhKernel ((j + 1 : ℝ) * d) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      apply sum_le_sum
      intro j hj
      have hp : 0 < (j + 1 : ℝ) * d := by positivity
      exact logTanhKernel_antitone hp (hp.trans_le (hv _ (mem_range.mp hj)))
        (hv _ (mem_range.mp hj))
    _ ≤ _ := hs m
    _ ≤ ∫ x in Ioi (0 : ℝ), logTanhKernel x := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      apply integral_mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) _
        hi.integrableOn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact (term_hasSum hx).nonneg (fun k => by unfold term oddRate; positivity)
    _ = _ := integral_logTanhKernel_Ioi

/-- Logarithmic coordinates turn the Cauchy residual factor into the interaction kernel. -/
lemma cauchyFactor_abs_exp {x y : ℝ} (h : y < x) :
    |(exp y - exp x) / (exp y + exp x)| = exp (-logTanhKernel (x - y)) := by
  have he : tanh ((x - y) / 2) = (exp x - exp y) / (exp x + exp y) := by
    rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity)]
    have h' : exp ((x - y) / 2) * exp y = exp (-((x - y) / 2)) * exp x := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    linarith
  rw [logTanhKernel, neg_neg, he, exp_log (abs_pos.mpr (div_ne_zero
    (sub_ne_zero.mpr (ne_of_gt (exp_lt_exp.mpr h))) (by positivity)))]
  rw [abs_div, abs_div, abs_sub_comm, add_comm]

/-- The mass lost at the singular endpoint in the midpoint integral comparison. -/
theorem sum_logTanhKernel_midpoint_le {d : ℝ} (hd : 0 < d) (m : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j < m, (j + 1 : ℝ) * d ≤ v j) :
    d * ∑ j ∈ range m, logTanhKernel (v j) + d / 2 * log (2 / d) ≤ π ^ 2 / 4 := by
  let b (j : ℕ) := ((j : ℝ) + 1 / 2) * d
  have hi : Integrable logTanhKernel := by
    by_contra h
    have hz := (integral_undef h).symm.trans integral_logTanhKernel
    linarith [sq_pos_of_pos pi_pos]
  have hterm (k j : ℕ) : d * term k ((j + 1 : ℝ) * d) ≤
      ∫ x in b j..b (j + 1), term k x := by
    let c := ((j : ℝ) + 1) * d
    let T := term k c
    let f := fun x => T * (1 - oddRate k * (x - c))
    have hT : 0 ≤ T := by dsimp [T, term]; positivity [oddRate_pos k]
    have hle (x : ℝ) : f x ≤ term k x := by
      have he := add_one_le_exp (-oddRate k * (x - c))
      calc
        _ ≤ T * exp (-oddRate k * (x - c)) := by dsimp [f]; gcongr; linarith
        _ = _ := by dsimp [T, term]; rw [mul_assoc, ← exp_add]; ring_nf
    have hF (x : ℝ) : HasDerivAt (fun x => T * (x - oddRate k * (x - c) ^ 2 / 2)) (f x) x := by
      convert (((hasDerivAt_id x).sub (((((hasDerivAt_id x).sub_const c).pow 2).const_mul
        (oddRate k)).div_const 2)).const_mul T) using 1
      · simp
      · dsimp [f]
        ring
    have hI : ∫ x in b j..b (j + 1), f x = d * T := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
        ((show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _)]
      dsimp [b, c]; push_cast; ring
    rw [← hI]
    exact intervalIntegral.integral_mono_on (by dsimp [b]; push_cast; linarith)
      ((show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _)
      ((show Continuous (term k) by unfold term; fun_prop).intervalIntegrable _ _)
      (fun x _ => hle x)
  have step (j : ℕ) : d * logTanhKernel ((j + 1 : ℝ) * d) ≤
      ∫ x in b j..b (j + 1), logTanhKernel x := by
    have hab : b j ≤ b (j + 1) := by dsimp [b]; push_cast; linarith
    rw [intervalIntegral.integral_of_le hab]
    let μ := volume.restrict (Ioc (b j) (b (j + 1)))
    have hpos : 0 < b j := by dsimp [b]; positivity
    have hInt (k : ℕ) : Integrable (term k) μ :=
      (show Continuous (term k) by unfold term; fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hpartial (N : ℕ) : ∫ x, ∑ k ∈ range N, term k x ∂μ ≤ ∫ x, logTanhKernel x ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ fun k _ => hInt k) hi.integrableOn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      have H := term_hasSum (hpos.trans hx.1)
      rw [← H.tsum_eq]
      exact H.summable.sum_le_tsum _ (fun k _ => by unfold term; positivity [oddRate_pos k])
    have hsum := term_hasSum (show 0 < (j + 1 : ℝ) * d by positivity)
    apply le_of_tendsto (hsum.mul_left d).tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro N
    apply le_trans (sum_le_sum fun k (_ : k ∈ range N) => hterm k j)
    have H := hpartial N
    rw [integral_finsetSum _ fun k _ => hInt k] at H
    simpa only [intervalIntegral.integral_of_le hab] using H
  have hfirst : d / 2 * log (2 / d) ≤ ∫ x in 0..b 0, logTanhKernel x := by
    have hb : b 0 = d / 2 := by simp [b]; ring
    rw [hb]
    have H := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by positivity : 0 ≤ d / 2)
      (f := fun _ => log (2 / d)) intervalIntegrable_const hi.intervalIntegrable
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
    apply H
    intro x hx
    have hx' := hx.1
    have he := exp_pos (-x)
    have hex := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx')
    have ht : tanh (x / 2) = (1 - exp (-x)) / (1 + exp (-x)) := by
      rw [tanh_eq]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      have h : exp (x / 2) * exp (-x) = exp (-(x / 2)) := by rw [← exp_add]; ring_nf
      nlinarith
    have hp : 0 < tanh (x / 2) := ht ▸ div_pos (sub_pos.mpr hex) (by positivity)
    have hlt : tanh (x / 2) ≤ d / 2 := by
      rw [ht]
      exact (div_le_self (sub_nonneg.mpr hex.le) (by linarith)).trans
        (by linarith [add_one_le_exp (-x), hx.2])
    rw [logTanhKernel, abs_of_pos hp, show 2 / d = (d / 2)⁻¹ by ring, log_inv]
    exact neg_le_neg (log_le_log hp hlt)
  have hs (j : ℕ) : d * ∑ i ∈ range j, logTanhKernel ((i + 1 : ℝ) * d) + d / 2 * log (2 / d) ≤
      ∫ x in 0..b j, logTanhKernel x := by
    induction j with
    | zero => simpa using hfirst
    | succ j ih =>
      rw [sum_range_succ, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
        (b := b j) hi.intervalIntegrable hi.intervalIntegrable]
      linarith [step j]
  apply le_trans (b := d * ∑ j ∈ range m, logTanhKernel ((j + 1 : ℝ) * d) + _)
  · gcongr with j hj
    have hp : 0 < (j + 1 : ℝ) * d := by positivity
    exact logTanhKernel_antitone hp (hp.trans_le (hv _ (mem_range.mp hj))) (hv _ (mem_range.mp hj))
  apply (hs m).trans
  rw [← integral_logTanhKernel_Ioi, intervalIntegral.integral_of_le (by dsimp [b]; positivity)]
  apply integral_mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) _
    hi.integrableOn
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (term_hasSum hx).nonneg (fun k => by unfold term; positivity [oddRate_pos k])

end Erdos.Problem524
