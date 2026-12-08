module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Erdos.Problem524.ThetaOneInterface
public import Erdos.Problem524.LogTanhIntegral

/-!
# Erdos/Problem524/CauchyPotentialUpper.lean
-/

@[expose] public section

namespace Erdos.Problem524

open MeasureTheory Real Finset Set

private noncomputable def featureAt (k t : ℝ) :=
  (Ioi t).indicator (fun s => exp (k * (t - s)))

private noncomputable def ramp (w : ℝ) :=
  (Ioc 0 w).indicator (fun s => w - s)

/-- A one-sided exponential feature gives the two-sided exponential Gram kernel. -/
private lemma feature_product {k : ℝ} (hk : 0 < k) (t u : ℝ) :
    Integrable (fun s => featureAt k t s * featureAt k u s) ∧
    ∫ s, featureAt k t s * featureAt k u s = exp (-k * |t - u|) / (2 * k) := by
  let c := exp (k * (t + u))
  have heq : (fun s => featureAt k t s * featureAt k u s) =
      (Ioi (max t u)).indicator (fun s => c * exp ((-(2 * k)) * s)) := by
    funext s
    by_cases ht : t < s <;> by_cases hu : u < s <;>
      simp [featureAt, indicator, ht, hu, c, ← exp_add]
    ring_nf
  rw [heq]
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (by linarith) _).const_mul c)
  · rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (by linarith)]
    dsimp [c]
    rw [neg_div_neg_eq, ← mul_div_assoc, ← exp_add]
    congr 2
    rcases le_total t u with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma ramp_feature {k w t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    Integrable (fun s => ramp w s * featureAt k t s) ∧
    (w - 1 - t) / k ≤ ∫ s, ramp w s * featureAt k t s := by
  have hk' : 0 < k := by linarith
  let f := fun s => (w - s) * exp (k * (t - s))
  have heq : (fun s => ramp w s * featureAt k t s) = (Ioc t w).indicator f := by
    funext s
    by_cases ht' : t < s
    · simp [ramp, featureAt, f, indicator, ht', ht.trans_lt ht']
    · simp [ramp, featureAt, f, indicator, ht']
  have hc : Continuous f := by dsimp [f]; fun_prop
  rw [heq]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self), ?_⟩
  rw [integral_indicator measurableSet_Ioc]
  by_cases htw : t ≤ w
  · rw [← intervalIntegral.integral_of_le htw]
    let F := fun s => ((s - w) / k + 1 / k ^ 2) * exp (k * (t - s))
    have hF (s : ℝ) : HasDerivAt F (f s) s := by
      convert (((((hasDerivAt_id s).sub_const w).div_const k).add_const (1 / k ^ 2)).mul
        ((((hasDerivAt_id s).const_sub t).const_mul k).exp)) using 1
      · ext x; simp [F]
      · dsimp [f]
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (hc.intervalIntegrable _ _)]
    dsimp [F]
    simp only [sub_self, zero_div, zero_add, mul_zero, exp_zero, mul_one]
    field_simp
    nlinarith [exp_pos (k * (t - w))]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge htw), setIntegral_empty]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk'.le

private lemma ramp_square {w : ℝ} (hw : 0 ≤ w) :
    Integrable (fun s => ramp w s ^ 2) ∧ ∫ s, ramp w s ^ 2 = w ^ 3 / 3 := by
  have heq : (fun s => ramp w s ^ 2) = (Ioc 0 w).indicator (fun s => (w - s) ^ 2) := by
    funext s
    by_cases h : s ∈ Ioc 0 w <;> simp [ramp, h]
  rw [heq]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    ((show Continuous (fun s : ℝ => (w - s) ^ 2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self), ?_⟩
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hw,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ 2), sub_self, sub_zero, integral_pow]
  norm_num

/-- Completing a square in the exponential features against a shifted ramp.
The unit shift pays for the exponential's first moment at every rate at least one. -/
private theorem exponential_energy {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    {k w b : ℝ} (hk : 1 ≤ k) (hw : 0 ≤ w) (hb : 0 ≤ b) :
    2 * b * (∑ i, (w - 1 - t i) / k) ≤
      (∑ i, ∑ j, exp (-k * |t i - t j|) / (2 * k)) + b ^ 2 * (w ^ 3 / 3) := by
  let F := featureAt k
  have hp i j := feature_product (by linarith : 0 < k) (t i) (t j)
  have hr i := ramp_feature (w := w) hk (ht i)
  let X := fun s => ∑ i, F (t i) s
  have heq : (fun s => X s ^ 2) = fun s => ∑ i, ∑ j, F (t i) s * F (t j) s := by
    funext s
    simp only [X, sq, sum_mul, mul_sum]
    exact sum_comm
  have hcross : (fun s => ramp w s * X s) = fun s => ∑ i, ramp w s * F (t i) s := by
    funext s; simp [X, mul_sum]
  have hXX : Integrable (fun s => X s ^ 2) := heq ▸
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hp i j).1
  have hRX : Integrable (fun s => ramp w s * X s) := hcross ▸
    integrable_finsetSum _ fun i _ => (hr i).1
  have h := integral_mono ((hRX.const_mul (2 * b))) (hXX.add ((ramp_square hw).1.const_mul (b ^ 2)))
    (fun s => (by dsimp; nlinarith only [sq_nonneg (X s - b * ramp w s)]))
  change (∫ s, 2 * b * (ramp w s * X s)) ≤ ∫ s, X s ^ 2 + b ^ 2 * ramp w s ^ 2 at h
  rw [integral_const_mul, integral_add hXX ((ramp_square hw).1.const_mul _),
    integral_const_mul, (ramp_square hw).2, heq, hcross,
    integral_finsetSum _ (fun i _ => (hr i).1),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hp i j).1)] at h
  simp_rw [integral_finsetSum _ (fun j _ => (hp _ j).1), fun i j => (hp i j).2] at h
  exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hr i).2) (by positivity)) h


private def rate (j : ℕ) : ℝ := 2 * j + 1
private noncomputable def mass (N : ℕ) := ∑ j ∈ range N, 4 / (rate j) ^ 2
private noncomputable def potential (N : ℕ) (x : ℝ) :=
  ∑ j ∈ range N, 2 / rate j * exp (-rate j * |x|)

private lemma rate_ge (j : ℕ) : 1 ≤ rate j := by dsimp [rate]; linarith [Nat.cast_nonneg (α := ℝ) j]
private lemma rate_pos (j : ℕ) : 0 < rate j := zero_lt_one.trans_le (rate_ge _)

private lemma potential_le {x : ℝ} (hx : x ≠ 0) (N : ℕ) :
    potential N x ≤ logTanhKernel |x| := by
  have H := hasSum_logTanhKernel (abs_pos.mpr hx)
  rw [← H.tsum_eq]
  exact H.summable.sum_le_tsum _ fun j _ => by
    exact mul_nonneg (div_nonneg (by norm_num) (rate_pos j).le) (exp_pos _).le

private lemma potential_diag (N : ℕ) : potential (N + 1) 0 ≤ 2 + log (2 * N + 1) := by
  induction N with
  | zero => simp [potential, rate]
  | succ N ih =>
    have h1 : 0 < (2 * (N : ℝ) + 1) := by positivity
    have h3 : 0 < (2 * (N : ℝ) + 3) := by positivity
    have H := one_sub_inv_le_log_of_pos (div_pos h3 h1)
    rw [log_div h3.ne' h1.ne', inv_div] at H
    have heq : 1 - (2 * N + 1) / (2 * N + 3) = 2 / (2 * (N : ℝ) + 3) := by field_simp; ring
    rw [heq] at H
    simp only [potential, abs_zero, mul_zero, exp_zero, mul_one] at ih ⊢
    rw [sum_range_succ]
    simp only [rate, Nat.cast_succ, mul_add, mul_one] at *
    ring_nf at H ih ⊢
    linarith

private lemma mass_lower {N : ℕ} (hN : 0 < N) :
    4 ≤ mass N ∧ π ^ 2 / 2 ≤ mass N + 1 / N := by
  constructor
  · calc
      _ = 4 / rate 0 ^ 2 := by norm_num [rate]
      _ ≤ _ := single_le_sum (f := fun j => 4 / rate j ^ 2) (fun j _ => by positivity)
        (mem_range.mpr hN)
  have hsum : HasSum (fun j : ℕ => 4 / rate j ^ 2) (π ^ 2 / 2) := by
    convert hasSum_oddBasel.mul_left 2 using 1
    · ext j; dsimp [rate]; ring
    · ring
  have htail (j : ℕ) (hj : 0 < j) : 4 / rate j ^ 2 ≤ 1 / (j : ℝ) - 1 / (j + 1) := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    dsimp [rate]
    field_simp
    nlinarith
  have hb (l : ℕ) : mass (N + l) ≤ mass N + 1 / N - 1 / ((N : ℝ) + l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      change (∑ j ∈ range ((N + l) + 1), _) ≤ _
      rw [sum_range_succ]
      have H := htail (N + l) (by omega)
      push_cast at H ⊢
      change mass (N + l) + _ ≤ _
      convert (add_le_add ih H) using 1
      ring_nf
  apply le_of_tendsto hsum.tendsto_sum_nat
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (hb l).trans (sub_le_self _ (by positivity))


private lemma potential_diag_lower (N : ℕ) : log (2 * (N : ℝ) + 1) ≤ potential N 0 := by
  induction N with
  | zero => simp [potential]
  | succ N ih =>
    have h1 : 0 < 2 * (N : ℝ) + 1 := by positivity
    have h3 : 0 < 2 * (N : ℝ) + 3 := by positivity
    have H := log_le_sub_one_of_pos (div_pos h3 h1)
    rw [log_div h3.ne' h1.ne', show (2 * (N : ℝ) + 3) / (2 * N + 1) - 1 =
      2 / (2 * N + 1) by field_simp; ring] at H
    simp only [potential, abs_zero, mul_zero, exp_zero, mul_one] at ih ⊢
    rw [sum_range_succ]
    simp only [rate, Nat.cast_succ] at *
    ring_nf at ih H ⊢
    linarith

private lemma mass_integral (N : ℕ) : ∫ x, potential N x = mass N := by
  have one (j : ℕ) : Integrable (fun x => exp (-rate j * |x|)) ∧
      ∫ x, exp (-rate j * |x|) = 2 / rate j := by
    let k := rate j
    let f := fun x : ℝ => exp (-k * |x|)
    have hk : 0 < k := rate_pos _
    have H : ∫ x in Ioi 0, f x = 1 / k := by
      calc
        _ = ∫ x in Ioi (0 : ℝ), exp (-k * x) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          simp [f, abs_of_pos (show 0 < x from hx)]
        _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]; simp
    have H' := integral_comp_neg_Ioi 0 f
    simp only [f, abs_neg, neg_zero] at H'
    change (∫ x in Ioi 0, f x) = ∫ x in Iic 0, f x at H'
    rw [H] at H'
    have hp : 1 / k ≠ 0 := (one_div_pos.mpr hk).ne'
    have hi : Integrable f := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ)), integrableOn_union, compl_Ioi]
      exact ⟨by_contra fun h => hp (H.symm.trans (integral_undef h)),
        by_contra fun h => hp (H'.trans (integral_undef h))⟩
    refine ⟨hi, ?_⟩
    have h := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hi
    rw [H, compl_Ioi, ← H'] at h
    change ∫ x, f x = 2 / k
    rw [← h]
    ring
  unfold potential mass
  rw [integral_finsetSum _ (fun j _ => (one j).1.const_mul _)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul, (one j).2]
  ring

private lemma cutoff_diag_upper {u : ℝ} (hu : 2 ≤ u) :
    potential (⌊u⌋₊ + 1) 0 ≤ log u + 4 := by
  have hup : 0 < u := by linarith
  have hl : log (2 * (⌊u⌋₊ : ℝ) + 1) ≤ log (3 * u) :=
    log_le_log (by positivity) (by linarith [Nat.floor_le hup.le])
  rw [log_mul (by norm_num) hup.ne'] at hl
  linarith [potential_diag ⌊u⌋₊, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- Two-sided diagonal and mass errors for the finite odd exponential regularization. -/
theorem cauchyPotential_regularization {u : ℝ} (hu : 2 ≤ u) :
    ∃ h : ℝ → ℝ, (∀ x, 0 ≤ h x) ∧ (∀ x ≠ 0, h x ≤ logTanhKernel |x|) ∧
      log u ≤ h 0 ∧ h 0 ≤ log u + 4 ∧
      π ^ 2 / 2 - 1 / u ≤ (∫ x, h x) ∧ (∫ x, h x) ≤ π ^ 2 / 2 := by
  let N := ⌊u⌋₊ + 1
  have hup : 0 < u := by linarith
  have hN : u ≤ (N : ℝ) := by
    dsimp [N]; push_cast; exact (Nat.lt_floor_add_one _).le
  refine ⟨potential N, fun x => sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (by norm_num) (rate_pos j).le) (exp_pos _).le,
    fun _ hx => potential_le hx N, ?_, ?_, ?_, ?_⟩
  · exact (log_le_log hup (by linarith : u ≤ 2 * (N : ℝ) + 1)).trans (potential_diag_lower N)
  · exact cutoff_diag_upper hu
  · rw [mass_integral]
    linarith [(mass_lower (N := N) (by dsimp [N]; omega)).2, one_div_le_one_div_of_le hup hN]
  · rw [mass_integral]
    have H := hasSum_oddBasel.mul_left 2
    have hs := H.summable.sum_le_tsum (range N) (fun j _ => by
      change 0 ≤ 2 * (2 / (2 * (j : ℝ) + 1) ^ 2)
      positivity)
    rw [H.tsum_eq] at hs
    convert hs using 1
    · apply sum_congr rfl
      intro j _
      dsimp [rate]
      ring
    · ring

private lemma potential_energy {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (N : ℕ) (hA : 0 < mass N) {w : ℝ} (hw : 0 ≤ w) :
    (∑ i, (w - 1 - t i)) ≤ (∑ i, ∑ j, potential N (t i - t j)) + w ^ 3 / (12 * mass N) := by
  let a := mass N
  have hstep (j : ℕ) : (4 / rate j ^ 2) * (∑ i, (w - 1 - t i)) ≤
      a * (∑ i, ∑ l, 2 / rate j * exp (-rate j * |t i - t l|)) +
      (4 / rate j ^ 2) * (w ^ 3 / (12 * a)) := by
    let k := rate j
    have hk : 0 < k := rate_pos _
    have ha : 0 < a := hA
    have h := exponential_energy t ht (k := k) (b := 1 / (2 * a * k)) (rate_ge j) hw (by positivity)
    rw [← sum_div] at h
    simp_rw [← sum_div] at h
    simp_rw [← mul_sum]
    change 4 / k ^ 2 * _ ≤ a * (2 / k * _) + 4 / k ^ 2 * _
    apply le_trans (b := (4 * a) * (2 * (1 / (2 * a * k)) * ((∑ i, (w - 1 - t i)) / k)))
    · field_simp
      linarith
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * a)).trans
    field_simp
    linarith
  have H := sum_le_sum (s := range N) fun j _ => hstep j
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← mul_sum] at H
  change a * _ ≤ a * _ + a * _ at H
  rw [← mul_add] at H
  have H' := le_of_mul_le_mul_left H hA
  unfold potential
  conv_rhs =>
    enter [1, 2, i]
    rw [sum_comm]
  rwa [sum_comm] at H'


private lemma log_factor_le {x y : ℝ} (hxy : x ≠ y) (N : ℕ) :
    log |(exp x - exp y) / (exp x + exp y)| ≤ -potential N (x - y) := by
  have he : |(exp x - exp y) / (exp x + exp y)| = exp (-logTanhKernel |x - y|) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [abs_of_neg (sub_neg.mpr h), neg_sub]
      exact cauchyFactor_abs_exp h
    · rw [abs_of_pos (sub_pos.mpr h), ← cauchyFactor_abs_exp h, abs_div, abs_div,
        abs_sub_comm (exp x), add_comm (exp x)]
  rw [he, log_exp]
  exact neg_le_neg (potential_le (sub_ne_zero.mpr hxy) N)

private lemma triangle_sum (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (m : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range m, f i j =
      ∑ i ∈ range m, (f i i + 2 * ∑ j ∈ range i, f i j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (f := fun i => f i i + _)]
    simp_rw [sum_range_succ (f := fun j => f _ j)]
    rw [sum_add_distrib, ih]
    rw [show (∑ i ∈ range m, f i m) = ∑ i ∈ range m, f m i from sum_congr rfl fun i _ => hf i m]
    ring

private theorem det_le_ramp {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (N : ℕ) (ha : 0 < mass N) (u w : ℝ) (hw : 0 ≤ w)
    (hd : u + potential N 0 ≤ w - 1) :
    (exp u • cauchyMatrix t).det ≤ exp (w ^ 3 / (12 * mass N)) := by
  classical
  let D := (exp u • cauchyMatrix t).det
  by_cases hpos : 0 < D
  · let x (i : ℕ) := if hi : i < m then t ⟨i, hi⟩ else 0
    have hx (i : Fin m) : x i = t i := dite_eq_left i.isLt
    have hinj : Function.Injective t := by
      intro i j h
      by_contra hij
      have hz : D = 0 := Matrix.det_zero_of_row_eq hij (by
        funext l; simp [cauchyMatrix, h, Matrix.smul_apply])
      linarith
    have hin : InjOn x (Set.Iio m) := by
      intro i hi j hj he
      have e := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩)
        (by simpa [x, show i < m from hi, show j < m from hj] using he)
      exact congrArg Fin.val e
    let a := fun i => exp (x i)
    have he := cauchy_log_energy a (fun _ => exp_pos _) m (fun i hi j hj h =>
      hin hi hj (exp_injective h)) u
    have hD : D = Matrix.det (exp u • (fun i j => 1 / (a i + a j) : Matrix (Fin m) (Fin m) ℝ)) := by
      simp only [D, a, hx]
      rfl
    rw [← hD] at he
    apply (log_le_iff_le_exp hpos).mp
    rw [he]
    let f := fun i j => potential N (x i - x j)
    have h1 : ∀ i : Fin m, u - log (2 * a i) +
        2 * ∑ j ∈ range i, log |(a i - a j) / (a i + a j)| ≤
        (w - 1 - x i) - (f i i + 2 * ∑ j ∈ range i, f i j) := by
      intro i
      have hpair : ∑ j ∈ range i, log |(a i - a j) / (a i + a j)| ≤ ∑ j ∈ range i, -f i j := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact log_factor_le (fun H => hj'.ne (hin (hj'.trans i.isLt) i.isLt H.symm)) N
      rw [sum_neg_distrib] at hpair
      rw [log_mul (by norm_num) (exp_pos _).ne', show log (a i) = x i from log_exp _]
      have hii : f i i = potential N 0 := by simp [f]
      rw [hii]
      linarith [log_nonneg (by norm_num : 1 ≤ (2 : ℝ))]
    apply (sum_le_sum fun i _ => h1 i).trans
    rw [sum_sub_distrib, sub_le_iff_le_add]
    have H := potential_energy t ht N ha hw
    have Htri := triangle_sum f (fun i j => by simp only [f, potential, abs_sub_comm (x i)]) m
    simp only [← Fin.sum_univ_eq_sum_range (n := m)] at Htri
    rw [← Htri, add_comm]
    simp only [f, hx]
    exact H
  · exact (not_lt.mp hpos).trans (exp_pos _).le


/-- Uniform Cauchy determinant estimate at quadratic precision. -/
theorem cauchyDetUpper : CauchyDetUpper := by
  refine ⟨50, 2, by norm_num, le_rfl, ?_⟩
  intro u hu m t ht
  let N := ⌊u⌋₊ + 1
  let a := mass N
  let A := π ^ 2 / 2
  let z := u + log u
  let w := z + 5
  have hup : 0 < u := by linarith
  have hN : u ≤ (N : ℝ) := by
    dsimp [N]; push_cast; exact (Nat.lt_floor_add_one _).le
  obtain ⟨ha, htail⟩ := mass_lower (N := N) (by dsimp [N]; omega)
  change 4 ≤ a at ha
  change A ≤ a + 1 / N at htail
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [pi_gt_three, sq_nonneg (π - 3)]
  have hap : 0 < a := by linarith
  have hAp : 0 < A := by linarith
  have htail' : A - a ≤ 1 / u := by linarith [one_div_le_one_div_of_le hup hN]
  have hz : 0 ≤ z := by dsimp [z]; linarith [log_nonneg (by linarith : 1 ≤ u)]
  have hzu : z ≤ 2 * u := by dsimp [z]; linarith [log_le_self hup.le]
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hwu : w ≤ 5 * u := by dsimp [w]; linarith
  apply (det_le_ramp t ht N hap u w hw ?_).trans
  · apply exp_le_exp.mpr
    change w ^ 3 / (12 * a) ≤ z ^ 3 / (6 * π ^ 2) + 50 * u ^ 2
    have hinv : 1 / a ≤ 1 / A + 1 / u := by
      have hprod : 1 ≤ a * A := one_le_mul_of_one_le_of_one_le (by linarith) hA
      have hh := (le_div_iff₀ hup).mp htail'
      field_simp
      nlinarith only [hh, hprod]
    have hcost := mul_le_mul_of_nonneg_left hinv (pow_nonneg hw 3)
    have hwcube := pow_le_pow_left₀ hw hwu 3
    have hwdiv : w ^ 3 / u ≤ 125 * u ^ 2 := (div_le_iff₀ hup).mpr (by linarith only [hwcube])
    have hzsq := pow_le_pow_left₀ hz hzu 2
    have hdiff : w ^ 3 - z ^ 3 ≤ 400 * u ^ 2 := by
      dsimp [w]
      nlinarith only [hzsq, hzu, hu, mul_nonneg (by linarith : 0 ≤ u - 2) hup.le,
        sq_nonneg (u - 2)]
    have hdiff' : w ^ 3 / A - z ^ 3 / A ≤ 400 * u ^ 2 := by
      rw [← sub_div, div_le_iff₀ hAp]
      exact hdiff.trans (le_mul_of_one_le_right (by positivity) hA)
    rw [show 6 * π ^ 2 = 12 * A by dsimp [A]; ring]
    simp only [← div_eq_mul_inv, one_div, mul_add] at hcost
    ring_nf at hcost hdiff' hwdiv ⊢
    linarith only [hcost, hdiff', hwdiv, sq_nonneg u]
  · change u + potential (⌊u⌋₊ + 1) 0 ≤ (u + log u + 5) - 1
    linarith [cutoff_diag_upper hu]

end Erdos.Problem524
