module

public import Mathlib.Probability.Independence.ZeroOne
public import Erdos.Problem524.ThetaOneAssembly

/-!
# Erdos/Problem524/ExactConstant.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Erdos.Problem1144
open scoped ENNReal

namespace Erdos.Problem524

/-- Drop the first `m` binary coordinates from the one-indexed coefficient sequence. -/
private def tailCoefficients (m : ℕ) (w : Omega) (k : ℕ) : ℝ :=
  if m < k then coefficients w k else 0

private lemma poly_sub_tail_abs_le (m : ℕ) (w : Omega) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    |poly (coefficients w) n x - poly (tailCoefficients m w) n x| ≤ (m : ℝ) := by
  have hx1 : |x| ≤ 1 := abs_le.mpr hx
  unfold poly
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ k ∈ Finset.range n,
      (coefficients w (k + 1) * x ^ (k + 1) - tailCoefficients m w (k + 1) * x ^ (k + 1))| ≤
      ∑ k ∈ Finset.range n, if k < m then (1 : ℝ) else 0 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k _
    by_cases hkm : k < m
    · rw [if_pos hkm]
      have hnot : ¬ m < k + 1 := by omega
      simp only [tailCoefficients, if_neg hnot, zero_mul, sub_zero, abs_mul, abs_pow,
        coefficients, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have heps : |eps w k| = 1 := by
        unfold eps
        cases w k <;> norm_num
      rw [heps, one_mul]
      exact pow_le_one₀ (abs_nonneg x) hx1
    · rw [if_neg hkm]
      have hlt : m < k + 1 := by omega
      simp [tailCoefficients, hlt]
  apply h1.trans
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card (show (Finset.range n).filter (fun k => k < m) ⊆
    Finset.range m from fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)).trans_eq
    (Finset.card_range m)

private lemma polyMax_abs_sub_tail_le (m : ℕ) (w : Omega) (n : ℕ) :
    |polyMax (coefficients w) n - polyMax (tailCoefficients m w) n| ≤ (m : ℝ) := by
  have hne : ((fun x => |poly (coefficients w) n x|) '' Icc (-1) 1).Nonempty :=
    ⟨_, 0, by norm_num, rfl⟩
  have hne' : ((fun x => |poly (tailCoefficients m w) n x|) '' Icc (-1) 1).Nonempty :=
    ⟨_, 0, by norm_num, rfl⟩
  have hbdd (a : ℕ → ℝ) : BddAbove ((fun x => |poly a n x|) '' Icc (-1) 1) :=
    isCompact_Icc.bddAbove_image (by unfold poly; fun_prop)
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    have hle : |poly (tailCoefficients m w) n x| ≤ polyMax (tailCoefficients m w) n :=
      le_csSup (hbdd _) ⟨x, hx, rfl⟩
    have hdiff := (abs_sub_abs_le_abs_sub (poly (coefficients w) n x)
      (poly (tailCoefficients m w) n x)).trans (poly_sub_tail_abs_le m w n hx)
    linarith
  · apply sub_le_iff_le_add.mpr
    apply csSup_le hne'
    rintro _ ⟨x, hx, rfl⟩
    have hle : |poly (coefficients w) n x| ≤ polyMax (coefficients w) n :=
      le_csSup (hbdd _) ⟨x, hx, rfl⟩
    have hdiff := (abs_sub_abs_le_abs_sub (poly (tailCoefficients m w) n x)
      (poly (coefficients w) n x)).trans
      (abs_sub_comm (poly (tailCoefficients m w) n x) (poly (coefficients w) n x) ▸
        poly_sub_tail_abs_le m w n hx)
    linarith

private lemma elementaryLowerScale_tendsto_atTop :
    Tendsto elementaryLowerScale atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hbase : Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / 2) /
      (Real.log (n : ℝ)) ^ envelopeCritical) atTop atTop := by
    have h := (tendsto_exp_div_rpow_atTop envelopeCritical).comp
      (hlog.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h' := h.const_mul_atTop (show 0 < (1 / 2 : ℝ) ^ envelopeCritical by positivity)
    refine h'.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [show Real.log (n : ℝ) / 2 = (1 / 2 : ℝ) * Real.log (n : ℝ) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hn.le]
    have hc : (1 / 2 : ℝ) ^ envelopeCritical ≠ 0 := by positivity
    field_simp [hc]
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0,
    hloglog.eventually_ge_atTop 1] with n hn hln hlln
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnp]
    ring_nf
  have hrpow : envelopeScale n ≤ Real.log (Real.log (n : ℝ)) := by
    unfold envelopeScale
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlln (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hexp : ((Real.log (n : ℝ)) ^ envelopeCritical)⁻¹ ≤
      Real.exp (-envelopeCritical * envelopeScale n) := by
    rw [Real.rpow_def_of_pos hln, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hpos := envelopeCritical_pos
    nlinarith [hrpow]
  unfold elementaryLowerScale envelopeThreshold
  rw [div_eq_mul_inv, hsqrt]
  exact mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)

/-- Coordinate `σ`-algebra of the `k`-th binary digit. -/
private abbrev coordSigma (k : ℕ) : MeasurableSpace Omega :=
  MeasurableSpace.comap (fun w : Omega => w k) (inferInstance : MeasurableSpace Bool)

private lemma coordSigma_le (k : ℕ) : coordSigma k ≤ (inferInstance : MeasurableSpace Omega) :=
  (measurable_pi_apply k).comap_le

private lemma measurable_tailPolyMax (m n : ℕ) :
    @Measurable Omega ℝ (⨆ i ≥ m, coordSigma i) _ (fun w => polyMax (tailCoefficients m w) n) := by
  let proj : Omega → (Fin n → Bool) := fun w i => w (m + i.val)
  let eval : (Fin n → Bool) → ℝ := fun v =>
    polyMax (fun k => if m < k then
      (if h : k - 1 - m < n then boolSign (v ⟨k - 1 - m, h⟩) else 0) else 0) n
  have hcomp : (fun w => polyMax (tailCoefficients m w) n) = eval ∘ proj := by
    funext w
    dsimp only [Function.comp_apply, eval, proj]
    unfold polyMax
    congr 1
    ext y
    simp only [Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;> congr 1 <;>
      unfold poly <;> apply Finset.sum_congr rfl <;> intro k hk <;>
      have hkn : k < n := Finset.mem_range.mp hk
    · by_cases hmk : m < k + 1
      · have hlt : k - m < n := by omega
        have heq : m + (k - m) = k := by omega
        simp [tailCoefficients, hmk, hlt, heq, coefficients, eps_eq_boolSign]
      · simp [tailCoefficients, hmk]
    · by_cases hmk : m < k + 1
      · have hlt : k - m < n := by omega
        have heq : m + (k - m) = k := by omega
        simp [tailCoefficients, hmk, hlt, heq, coefficients, eps_eq_boolSign]
      · simp [tailCoefficients, hmk]
  rw [hcomp]
  let _ : MeasurableSpace Omega := ⨆ i ≥ m, coordSigma i
  have hproj : Measurable proj := by
    refine Measurable.of_eval fun i => ?_
    have hle : coordSigma (m + i.val) ≤ ⨆ j ≥ m, coordSigma j :=
      le_iSup₂_of_le (m + i.val) (Nat.le_add_right m i.val) le_rfl
    exact (comap_measurable (fun w : Omega => w (m + i.val))).mono hle le_rfl
  exact (measurable_of_finite eval).comp hproj

/-- Tail event `{ω | liminf M_n(ω) / elementaryLowerScale n ≤ r}` written with rational slack. -/
private def liminfLeEvent (r : ℝ) : Set Omega :=
  {w | ∀ q : ℚ, 0 < q → ∀ N : ℕ, ∃ n ≥ N,
    polyMax (coefficients w) n / elementaryLowerScale n ≤ r + (q : ℝ)}

private lemma liminfLeEvent_eq_tail (r : ℝ) (m : ℕ) :
    liminfLeEvent r =
      {w | ∀ q : ℚ, 0 < q → ∀ N : ℕ, ∃ n ≥ N,
        polyMax (tailCoefficients m w) n / elementaryLowerScale n ≤ r + (q : ℝ)} := by
  ext w
  have hzero : Tendsto (fun n => (m : ℝ) / elementaryLowerScale n) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (elementaryLowerScale_tendsto_atTop.inv_tendsto_atTop).const_mul (m : ℝ)
  constructor
  · intro hw q hq N
    have hq2 : (0 : ℚ) < q / 2 := half_pos hq
    have hq2r : (0 : ℝ) < (q : ℝ) / 2 := by exact_mod_cast hq2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((hzero.eventually (Iio_mem_nhds hq2r)).and
        (elementaryLowerScale_tendsto_atTop.eventually_gt_atTop 0))
    obtain ⟨n, hn, hle⟩ := hw (q / 2) hq2 (max N N₁)
    have hn1 : N₁ ≤ n := (le_max_right N N₁).trans hn
    obtain ⟨hsmall, hpos⟩ := hN₁ n hn1
    refine ⟨n, (le_max_left N N₁).trans hn, ?_⟩
    have hdiff := polyMax_abs_sub_tail_le m w n
    have hsub : polyMax (tailCoefficients m w) n ≤ polyMax (coefficients w) n + (m : ℝ) := by
      linarith [(abs_le.mp hdiff).1]
    have hdiv : polyMax (tailCoefficients m w) n / elementaryLowerScale n ≤
        polyMax (coefficients w) n / elementaryLowerScale n + (m : ℝ) / elementaryLowerScale n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsub hpos.le
    have hqcast : ((q / 2 : ℚ) : ℝ) = (q : ℝ) / 2 := by push_cast; ring
    rw [hqcast] at hle
    linarith [show (m : ℝ) / elementaryLowerScale n < (q : ℝ) / 2 from hsmall]
  · intro hw q hq N
    have hq2 : (0 : ℚ) < q / 2 := half_pos hq
    have hq2r : (0 : ℝ) < (q : ℝ) / 2 := by exact_mod_cast hq2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((hzero.eventually (Iio_mem_nhds hq2r)).and
        (elementaryLowerScale_tendsto_atTop.eventually_gt_atTop 0))
    obtain ⟨n, hn, hle⟩ := hw (q / 2) hq2 (max N N₁)
    have hn1 : N₁ ≤ n := (le_max_right N N₁).trans hn
    obtain ⟨hsmall, hpos⟩ := hN₁ n hn1
    refine ⟨n, (le_max_left N N₁).trans hn, ?_⟩
    have hdiff := polyMax_abs_sub_tail_le m w n
    have hsub : polyMax (coefficients w) n ≤ polyMax (tailCoefficients m w) n + (m : ℝ) := by
      linarith [(abs_le.mp hdiff).2]
    have hdiv : polyMax (coefficients w) n / elementaryLowerScale n ≤
        polyMax (tailCoefficients m w) n / elementaryLowerScale n +
          (m : ℝ) / elementaryLowerScale n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsub hpos.le
    have hqcast : ((q / 2 : ℚ) : ℝ) = (q : ℝ) / 2 := by push_cast; ring
    rw [hqcast] at hle
    linarith [show (m : ℝ) / elementaryLowerScale n < (q : ℝ) / 2 from hsmall]

private lemma measurableSet_liminfLeEvent_tail (r : ℝ) :
    MeasurableSet[limsup coordSigma atTop] (liminfLeEvent r) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  rw [MeasurableSpace.measurableSet_iInf]
  intro m
  rw [liminfLeEvent_eq_tail r m]
  letI : MeasurableSpace Omega := ⨆ i ≥ m, coordSigma i
  simp only [setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => ?_
  have hmeas : Measurable (fun w => polyMax (tailCoefficients m w) n / elementaryLowerScale n) :=
    (measurable_tailPolyMax m n).div_const (elementaryLowerScale n)
  exact (MeasurableSet.const (n ≥ N)).inter (measurableSet_le hmeas measurable_const)

private lemma mu_liminfLeEvent_zero_or_one (r : ℝ) :
    mu (liminfLeEvent r) = 0 ∨ mu (liminfLeEvent r) = 1 :=
  measure_zero_or_one_of_measurableSet_limsup_atTop (m0 := MeasurableSpace.pi)
    coordSigma_le iIndepFun_coordinates (measurableSet_liminfLeEvent_tail r)

private lemma liminfLeEvent_mono {r s : ℝ} (hrs : r ≤ s) :
    liminfLeEvent r ⊆ liminfLeEvent s := fun _ hw q hq N => by
  obtain ⟨n, hn, hle⟩ := hw q hq N
  exact ⟨n, hn, hle.trans (by linarith)⟩

private lemma mem_liminfLeEvent_iff_liminf_le {w : Omega} {c C : ℝ}
    (hlo : ∀ᶠ n in atTop, c ≤ polyMax (coefficients w) n / elementaryLowerScale n)
    (hhi : ∃ᶠ n in atTop, polyMax (coefficients w) n / elementaryLowerScale n ≤ C)
    (r : ℝ) :
    w ∈ liminfLeEvent r ↔
      liminf (fun n => polyMax (coefficients w) n / elementaryLowerScale n) atTop ≤ r := by
  let f := fun n => polyMax (coefficients w) n / elementaryLowerScale n
  have hbl : IsBoundedUnder (· ≥ ·) atTop f := isBoundedUnder_of_eventually_ge hlo
  have hcb : IsCoboundedUnder (· ≥ ·) atTop f := .of_frequently_le hhi
  constructor
  · intro hw
    apply le_of_forall_gt
    intro a ha
    obtain ⟨q, hq0, hqa⟩ := exists_rat_btwn (sub_pos.mpr ha)
    have hfreq : ∃ᶠ n in atTop, f n ≤ r + (q : ℝ) :=
      frequently_atTop.mpr (hw q (by exact_mod_cast hq0))
    exact (liminf_le_of_frequently_le hfreq hbl).trans_lt (by linarith)
  · intro hle q hq N
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hlt : liminf f atTop < r + (q : ℝ) := lt_of_le_of_lt hle (by linarith)
    have hfreq : ∃ᶠ n in atTop, f n < r + (q : ℝ) :=
      frequently_lt_of_liminf_lt hcb hlt
    obtain ⟨n, hn, hfn⟩ := frequently_atTop.mp hfreq N
    exact ⟨n, hn, hfn.le⟩

/-- On the Rademacher space `Omega`, the normalized `liminf` equals a single deterministic
positive constant `K_*` almost surely, by Kolmogorov's 0–1 law. -/
theorem thetaOne_exact_liminf_mu (h : FiniteGaussSmallBallThetaOne) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ w ∂mu,
      liminf (fun n => polyMax (coefficients w) n / elementaryLowerScale n) atTop = K := by
  obtain ⟨lo, hi, γ, hlo, hlt, hγ, law⟩ := thetaOne_two_multipliers h
  have hhi := hlo.trans hlt
  have hd := ae_eventually_polyMax_ge_of_dyadic_sum _
    (thetaOne_dense hlo hγ (law.mono fun _ hn => hn.1))
  have hs := thetaOne_sparse hhi hγ (law.mono fun _ hn => hn.2)
  let c : ℝ := lo / 3
  let C : ℝ := 1 + hi * Real.exp envelopeCritical
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : c ≤ C := by
    have H := Real.one_le_exp envelopeCritical_pos.le
    dsimp [c, C]
    linarith only [mul_le_mul_of_nonneg_left H hhi.le, hlo, hlt]
  have hp : ∀ᶠ n : ℕ in atTop, 0 < elementaryLowerScale n :=
    elementaryLowerScale_tendsto_atTop.eventually_gt_atTop 0
  have hbdd_ae : ∀ᵐ w ∂mu,
      (∀ᶠ n in atTop, c ≤ polyMax (coefficients w) n / elementaryLowerScale n) ∧
      (∃ᶠ n in atTop, polyMax (coefficients w) n / elementaryLowerScale n ≤ C) := by
    filter_upwards [hd, hs] with w hwd hws
    exact ⟨(hwd.and hp).mono fun n hn => (le_div_iff₀ hn.2).2 hn.1,
      (hws.and_eventually hp).mono fun n hn => (div_le_iff₀ hn.2).2 hn.1⟩
  let S : Set ℝ := {r : ℝ | mu (liminfLeEvent r) = 1}
  have hCS : C ∈ S := by
    change mu (liminfLeEvent C) = 1
    have hsub : ∀ᵐ w ∂mu, w ∈ liminfLeEvent C := by
      filter_upwards [hbdd_ae] with w hw
      rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 C]
      exact liminf_le_of_frequently_le hw.2 (isBoundedUnder_of_eventually_ge hw.1)
    have hcompl : mu (liminfLeEvent C)ᶜ = 0 := by
      simpa [ae_iff, Set.compl_def] using hsub
    have hm : MeasurableSet (liminfLeEvent C) :=
      (limsup_le_iSup.trans (iSup_le coordSigma_le)) _ (measurableSet_liminfLeEvent_tail C)
    have hadd := measure_add_measure_compl (μ := mu) hm
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hS_bdd : BddBelow S := by
    refine ⟨c, fun r hr => ?_⟩
    by_contra hlt'
    push Not at hlt'
    have hdisj : ∀ᵐ w ∂mu, w ∉ liminfLeEvent r := by
      filter_upwards [hbdd_ae] with w hw
      rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 r]
      have hge := le_liminf_of_le (.of_frequently_le hw.2) hw.1
      linarith
    have hzero : mu (liminfLeEvent r) = 0 := by
      simpa [ae_iff] using hdisj
    have h1 : mu (liminfLeEvent r) = 1 := hr
    rw [hzero] at h1
    exact zero_ne_one h1
  let K : ℝ := sInf S
  have hcK : c ≤ K := le_csInf ⟨C, hCS⟩ fun r hr => by
    by_contra hlt'
    push Not at hlt'
    have hdisj : ∀ᵐ w ∂mu, w ∉ liminfLeEvent r := by
      filter_upwards [hbdd_ae] with w hw
      rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 r]
      have hge := le_liminf_of_le (.of_frequently_le hw.2) hw.1
      linarith
    have hzero : mu (liminfLeEvent r) = 0 := by simpa [ae_iff] using hdisj
    have h1 : mu (liminfLeEvent r) = 1 := hr
    rw [hzero] at h1
    exact zero_ne_one h1
  have hKpos : 0 < K := lt_of_lt_of_le hc hcK
  have hbelow (q : ℚ) : ∀ᵐ w ∂mu, (q : ℝ) < K → w ∉ liminfLeEvent q := by
    by_cases hq : (q : ℝ) < K
    · have hnot1 : mu (liminfLeEvent q) ≠ 1 := fun h1 =>
        not_le_of_gt hq (csInf_le hS_bdd h1)
      have h0 : mu (liminfLeEvent q) = 0 :=
        (mu_liminfLeEvent_zero_or_one q).resolve_right hnot1
      have hae : ∀ᵐ w ∂mu, w ∉ liminfLeEvent q := by
        simpa [ae_iff] using h0
      exact hae.mono fun _ hw _ => hw
    · exact ae_of_all _ fun _ h' => (hq h').elim
  have habove (q : ℚ) : ∀ᵐ w ∂mu, K < (q : ℝ) → w ∈ liminfLeEvent q := by
    by_cases hq : K < (q : ℝ)
    · obtain ⟨r, hrS, hrq⟩ := (csInf_lt_iff hS_bdd ⟨C, hCS⟩).mp hq
      have h1 : mu (liminfLeEvent q) = 1 := by
        apply le_antisymm (prob_le_one)
        exact hrS ▸ measure_mono (liminfLeEvent_mono hrq.le)
      have hm : MeasurableSet (liminfLeEvent q) :=
        (limsup_le_iSup.trans (iSup_le coordSigma_le)) _ (measurableSet_liminfLeEvent_tail q)
      have hcompl : mu (liminfLeEvent q)ᶜ = 0 := by
        have hadd := measure_add_measure_compl (μ := mu) hm
        rw [h1, measure_univ] at hadd
        have htop : (1 : ℝ≥0∞) ≠ ⊤ := by simp
        exact ENNReal.add_left_inj htop |>.mp (by simpa using hadd)
      have hae : ∀ᵐ w ∂mu, w ∈ liminfLeEvent q := by
        simpa [ae_iff, Set.compl_def] using hcompl
      exact hae.mono fun _ hw _ => hw
    · exact ae_of_all _ fun _ h' => (hq h').elim
  refine ⟨K, hKpos, ?_⟩
  filter_upwards [hbdd_ae, ae_all_iff.2 hbelow, ae_all_iff.2 habove] with w hw hbel habv
  apply le_antisymm
  · apply le_of_forall_gt
    intro a ha
    obtain ⟨q, hKq, hqa⟩ := exists_rat_btwn ha
    have hmem := habv q hKq
    rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 q] at hmem
    exact hmem.trans_lt hqa
  · apply le_of_forall_lt
    intro a ha
    obtain ⟨q, haq, hqK⟩ := exists_rat_btwn ha
    have hnmem := hbel q hqK
    rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 q] at hnmem
    exact haq.trans (lt_of_not_ge hnmem)

/-- Exact deterministic constant-factor lower envelope for Lebesgue-a.e. `t ∈ (0, 1)`. -/
theorem erdos524_theta1_exact_liminf_of_smallBall (h : FiniteGaussSmallBallThetaOne) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K := by
  obtain ⟨K, hK, H⟩ := thetaOne_exact_liminf_mu h
  exact ⟨K, hK, measurePreserving_binaryCode.quasiMeasurePreserving.ae H⟩

/-- Combined exact-constant theorem for Erdős Problem #524: on a single full Lebesgue-measure
subset of `(0, 1)`, the Salem–Zygmund upper envelope equals `1` and the normalized lower
envelope equals a single deterministic positive constant `K`. -/
theorem erdos524_exactConstant_of_smallBall (h : FiniteGaussSmallBallThetaOne) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K := by
  obtain ⟨K, hK, H⟩ := erdos524_theta1_exact_liminf_of_smallBall h
  exact ⟨K, hK, erdos524_upperEnvelope.and H⟩

end Erdos.Problem524
