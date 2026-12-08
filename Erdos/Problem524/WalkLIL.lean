module

public import Erdos.Problem524.UpperEnvelope
public import Erdos.Problem524.FiniteLindeberg
public import Erdos.Problem520.HarperBlockIndependence
public import Erdos.Problem520.HarperGaussianWalk
public import Erdos.Problem1144.HarperCandidateGaussianLowerTail
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Analysis.PSeries

/-!
# Sharp scalar LIL for the fair-coin coefficients

For the eventual bound, reflect the suffix after the first crossing and apply
Hoeffding at the right endpoint of each geometric interval. For the frequent
bound, compare a single block with a normal variable using the fourth-order
box comparison. The Gaussian tail dominates a harmonic series while the
comparison errors are summable. Independence gives infinitely many crossings.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Erdos.Problem1144
open scoped ENNReal Topology
namespace Erdos.Problem524

private def walk (n : ℕ) (w : Omega) := ∑ j ∈ Finset.range n, eps w j

/-- The degree-`n` endpoint uses precisely the first `n` coin signs. -/
theorem partialSum_coefficients (w : Omega) (n : ℕ) :
    partialSum (coefficients w) n = ∑ j ∈ Finset.range n, eps w j := by
  simp [partialSum, coefficients]

private lemma meas_walk (n : ℕ) : Measurable (walk n) :=
  Finset.measurable_sum _ fun j _ => measurable_eps j

private def hit (t : ℝ) (m : ℕ) : Set Omega :=
  {w | t ≤ |walk m w| ∧ ∀ j < m, |walk j w| < t}

private lemma meas_hit (t : ℝ) (m : ℕ) : MeasurableSet (hit t m) := by
  apply MeasurableSet.inter (measurableSet_le measurable_const (meas_walk m).abs)
  change MeasurableSet {w | ∀ j < m, |walk j w| < t}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (meas_walk j).abs measurable_const

private lemma hit_disjoint (t : ℝ) : Pairwise (fun i j => Disjoint (hit t i) (hit t j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro w hi hj
  rcases lt_or_gt_of_ne h with h | h
  · exact (hj.2 i h).not_ge hi.1
  · exact (hi.2 j h).not_ge hj.1

/-- Reflection after the first crossing bounds the running maximum by twice
the terminal two-sided tail. -/
private lemma maximal_tail (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    mu.real {w | ∃ j ≤ N, t ≤ |walk j w|} ≤
      4 * Real.exp (-t^2 / (2*N)) := by
  let T := {w | t ≤ |walk N w|}
  have hT : MeasurableSet T := measurableSet_le measurable_const (meas_walk N).abs
  let A := fun m => hit t m ∩ T
  have hA (m) : MeasurableSet (A m) := (meas_hit _ _).inter hT
  have href (m : ℕ) (hm : m ≤ N) : mu.real (hit t m) ≤ 2 * mu.real (A m) := by
    let s := Finset.Ico m N
    let F := freshSignFlip s
    have hold (j : ℕ) (hj : j ≤ m) (w : Omega) : walk j (F w) = walk j w := by
      unfold walk
      refine Finset.sum_congr rfl fun i hi => eps_freshSignFlip_of_notMem _ _ ?_
      simp only [s, Finset.mem_Ico, Finset.mem_range] at *
      omega
    have hr (w : Omega) : walk N (F w) + walk N w = 2 * walk m w := by
      have hs (v : Omega) := Finset.sum_range_add_sum_Ico (fun i => eps v i) hm
      change (∑ i ∈ Finset.range N, eps (F w) i) + _ = _
      unfold walk
      rw [← hs (F w), ← hs w, show (∑ i ∈ Finset.range m, eps (F w) i) = _ from hold m le_rfl w]
      have he : (∑ i ∈ s, eps (F w) i) = -(∑ i ∈ s, eps w i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi => eps_freshSignFlip_of_mem _ _ hi
      change _ + (∑ i ∈ s, eps (F w) i) + _ = _
      rw [he]
      dsimp [s, walk]
      ring
    have hsub : hit t m ⊆ A m ∪ F ⁻¹' A m := by
      intro w hw
      by_cases h : w ∈ T
      · exact Or.inl ⟨hw,h⟩
      right
      refine ⟨⟨by simpa only [hold m le_rfl] using hw.1, fun j hj => by
        simpa only [hold j hj.le] using hw.2 j hj⟩, ?_⟩
      change t ≤ |walk N (F w)|
      change ¬ t ≤ |walk N w| at h
      have hb := abs_add_le (walk N (F w)) (walk N w)
      rw [hr, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
      linarith [hw.1]
    have hf := (measurePreserving_freshSignFlip s).measure_preimage (hA m).nullMeasurableSet
    calc
      _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ = _ := by simp only [measureReal_def, F, hf, two_mul]
  let I := Finset.range (N+1)
  have cover : {w | ∃ j ≤ N, t ≤ |walk j w|} ⊆ ⋃ m ∈ I, hit t m := by
    rintro w ⟨j,hj,h⟩
    classical
    have hex : ∃ i, t ≤ |walk i w| := ⟨j,h⟩
    let m := Nat.find hex
    exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by
      have := Nat.find_min' hex h; dsimp [m]; omega), Nat.find_spec hex,
      fun i hi => lt_of_not_ge (Nat.find_min hex hi)⟩
  have hsum : (∑ m ∈ I, mu.real (A m)) ≤ mu.real T := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ hij => (hit_disjoint t hij).mono
      inter_subset_left inter_subset_left) (fun i _ => hA i)]
    exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)
  have prob : mu.real T ≤ 2 * Real.exp (-t^2 / (2*N)) := by
    have hp := measure_epsLinearForm_ge_le (Finset.range N) (fun _ => 1) ht
    have hn := measure_weighted_eps_neg_sum_ge_le (Finset.range N) (fun _ => 1) ht
    simp [epsLinearForm, Finset.sum_neg_distrib] at hp hn
    have hs : T ⊆ {w | t ≤ walk N w} ∪ {w | t ≤ -walk N w} := fun w hw =>
      le_abs.mp (show t ≤ |walk N w| from hw)
    exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (by unfold walk; linarith))
  calc
    _ ≤ _ := measureReal_mono (μ := mu) cover (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ I, 2 * mu.real (A m) := Finset.sum_le_sum fun m hm =>
      href m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith

private lemma upper_fixed (c : ℝ) (hc : 1 < c) :
    ∀ᵐ w ∂mu, ∀ᶠ n in atTop, |walk n w| ≤ c * lilScale n := by
  have hc0 := zero_lt_one.trans hc
  have hl := Real.log_pos hc
  let N := fun k : ℕ => ⌊c^(k+1)⌋₊
  let L := fun k : ℕ => Real.log ((k:ℝ) * Real.log c)
  let t := fun k : ℕ => c * Real.sqrt (2*c^k*L k)
  let A := fun k => {w | ∃ j ≤ N k, t k ≤ |walk j w|}
  have hkL : ∀ᶠ k : ℕ in atTop, 1 ≤ (k:ℝ) * Real.log c :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hl).eventually_ge_atTop 1
  have hs : Summable (fun k => mu.real (A k)) := by
    apply Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ =>
      (4 * (Real.log c)^(-c)) * (k:ℝ)^(-c))
    · exact (Real.summable_nat_rpow.mpr (by linarith : -c < -1)).mul_left
        (4 * (Real.log c)^(-c))
    filter_upwards [hkL, eventually_gt_atTop 0] with k hL hk
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    have hL0 : 0 ≤ L k := Real.log_nonneg hL
    have hn : 0 < N k := Nat.floor_pos.mpr (one_le_pow₀ hc.le)
    have hnf : (N k : ℝ) ≤ c^(k+1) := Nat.floor_le (by positivity)
    have he : -(t k)^2 / (2*(N k:ℝ)) ≤ -c * L k := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*N k)]
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [pow_succ] at hnf
      nlinarith [mul_nonneg (mul_nonneg hc0.le hL0) (sub_nonneg.mpr hnf)]
    calc
      _ ≤ _ := maximal_tail (N k) (t k) (mul_nonneg hc0.le (Real.sqrt_nonneg _))
      _ ≤ 4 * Real.exp (-c * L k) := by gcongr
      _ = _ := by
        dsimp [L]
        rw [mul_comm (-c), ← Real.rpow_def_of_pos (by positivity),
          Real.mul_rpow (by positivity) hl.le]
        ring
  have hfin := hs.tsum_ofReal_ne_top
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hfin
  filter_upwards [ae_eventually_notMem hfin] with w hw
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hw.and hkL)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (c^(K+1))] with n hn
  obtain ⟨k,hkn,hnk⟩ := exists_nat_pow_near ((one_le_pow₀ hc.le).trans hn) hc
  have hKk : K ≤ k := by
    by_contra! h
    exact (hn.trans_lt hnk).not_ge (pow_le_pow_right₀ hc.le (by omega))
  have hj : n ≤ N k := Nat.le_floor hnk.le
  have ht : |walk n w| < t k := lt_of_not_ge fun h => (hK k hKk).1 ⟨n,hj,h⟩
  apply ht.le.trans
  apply mul_le_mul_of_nonneg_left _ hc0.le
  apply Real.sqrt_le_sqrt
  have hlog := Real.log_le_log (pow_pos hc0 k) hkn
  rw [Real.log_pow] at hlog
  exact mul_le_mul (by rw [Nat.cast_ofNat]; gcongr) (Real.log_le_log (by linarith [(hK k hKk).2]) hlog)
    (Real.log_nonneg (hK k hKk).2) (by positivity)

/-- Almost surely the walk eventually lies below every multiple greater than one. -/
theorem rademacher_walkLIL_upper :
    ∀ᵐ w ∂mu, ∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, |partialSum (coefficients w) n| ≤ c * lilScale n := by
  obtain ⟨v, -, hv, hvlim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  filter_upwards [ae_all_iff.mpr (fun k => upper_fixed _ (hv k))] with w hw
  intro c hc
  obtain ⟨k,hk⟩ := (hvlim.eventually_lt_const hc).exists
  filter_upwards [hw k] with n hn
  exact (show |partialSum (coefficients w) n| ≤ v k * lilScale n by
    simpa only [partialSum_coefficients, walk] using hn).trans
      (mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _))

private lemma normalizedGaussian (m : ℕ) (hm : 0 < m) :
    MeasurePreserving (fun v : Fin m → ℝ => (∑ i, v i) / Real.sqrt m)
      (Measure.pi fun _ => gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun v : Fin m → ℝ => (∑ i, v i) / Real.sqrt m) =
    (· / Real.sqrt m) ∘ (fun v => ∑ i, v i) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), Erdos.Problem520.map_gaussianWalk_sum_eq,
    gaussianReal_map_div_const, zero_div]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt, hm.ne']

/-- Compare one disjoint block with a standard normal. The comparison error
is summable along geometric block lengths, uniformly in thresholds above one. -/
private lemma block_comparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s m : ℕ), 0 < m → ∀ x : ℝ, 1 ≤ x →
      (gaussianReal 0 1).real (Ioi ((1+η)*x)) ≤
        mu.real {w | x * Real.sqrt m < |∑ i ∈ Finset.Ico s (s+m), eps w i|} + C/m := by
  obtain ⟨C,hC,h⟩ := linearBoxComparison hη
  refine ⟨C,hC,?_⟩
  intro s m hm x hx
  let R := Measure.pi fun _ : Fin m => candidateRademacherLaw
  let G := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let D := x * Real.sqrt m
  have hx0 : 0 < x := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hD : 0 < D := by dsimp [D]; positivity
  let B := fun r : ℝ => {v : Fin m → ℝ | |∑ i, v i| ≤ r*D}
  have hmB (r) : MeasurableSet (B r) := measurableSet_le (by fun_prop) measurable_const
  have box (r) : linearBox ({()} : Finset Unit) (fun _ : Fin m => fun _ => D⁻¹) r = B r := by
    ext v
    simp [linearBox, B, ← div_eq_inv_mul, ← Finset.sum_div, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have hc := (h ({()} : Finset Unit) (fun _ : Fin m => fun _ => D⁻¹)).1
  simp only [box, Finset.card_singleton, Nat.cast_one, one_mul, abs_of_pos (inv_pos.mpr hD),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  have hbudget : (m:ℝ) * (D⁻¹)^4 ≤ 1/m := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hD _) hm0]
    dsimp only [D]
    rw [mul_pow, show Real.sqrt m ^ 4 = (Real.sqrt m ^ 2)^2 by ring,
      Real.sq_sqrt hm0.le]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) hx) (sq_nonneg (m:ℝ))]
  have hg := (normalizedGaussian m hm).measureReal_preimage
    (measurableSet_Ioi (a := (1+η)*x)).nullMeasurableSet
  have hsub : (fun v : Fin m → ℝ => (∑ i, v i) / Real.sqrt m) ⁻¹' Ioi ((1+η)*x) ⊆
      (B (1+η))ᶜ := by
    intro v hv hh
    have hv' := (lt_div_iff₀ (Real.sqrt_pos.2 hm0)).mp hv
    exact (not_lt_of_ge (show |∑ i, v i| ≤ (1+η)*D from hh))
      (by dsimp [D]; linarith [le_abs_self (∑ i, v i)])
  have hgt : (gaussianReal 0 1).real (Ioi ((1+η)*x)) ≤ G.real (B (1+η))ᶜ := by
    rw [← hg]; exact measureReal_mono hsub
  let q := fun i : Fin m => s + i.val
  have hq : Function.Injective q := fun i j e => Fin.ext (Nat.add_left_cancel e)
  have hr := (signBlockLaw q hq).measureReal_preimage (hmB 1).compl.nullMeasurableSet
  have hs : (fun w i => eps w (q i)) ⁻¹' (B 1)ᶜ =
      {w | x * Real.sqrt m < |∑ i ∈ Finset.Ico s (s+m), eps w i|} := by
    ext w
    simp [B, D, Finset.sum_Ico_eq_sum_range, q,
      ← Fin.sum_univ_eq_sum_range (fun i => eps w (s+i)) m]
  rw [hs] at hr
  rw [hr]
  have h1 := measureReal_add_measureReal_compl (μ := R) (hmB 1)
  have h2 := measureReal_add_measureReal_compl (μ := G) (hmB (1+η))
  simp only [probReal_univ] at h1 h2
  change R.real (B 1) ≤ G.real (B (1+η)) + _ at hc
  linarith [mul_le_mul_of_nonneg_left hbudget hC,
    show C * (1/(m:ℝ)) = C/m by ring]

private noncomputable def logScale (R k : ℕ) := Real.sqrt (2 * Real.log (((k:ℝ)+1) * Real.log R))

private lemma block_crossings (R : ℕ) (hR : 1 < R) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᵐ w ∂mu, ∃ᶠ k in atTop, a * logScale R k * Real.sqrt ((R-1)*R^k : ℕ) <
      |∑ i ∈ Finset.Ico (R^k) (R^(k+1)), eps w i| := by
  have hR' : (1:ℝ) < R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := by linarith
  have hl := Real.log_pos hR'
  let m := fun k : ℕ => (R-1)*R^k
  have hm (k) : 0 < m k := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hnext (k : ℕ) : R^k + m k = R^(k+1) := by
    dsimp [m]; rw [pow_succ, mul_comm (R-1), add_comm, ← Nat.mul_succ, show (R-1).succ = R by omega]
  let S := fun k : ℕ => Finset.Ico (R^k) (R^(k+1))
  let X := fun k (w : Omega) => ∑ i ∈ S k, eps w i
  let b := fun k => a * logScale R k * Real.sqrt (m k)
  let A := fun k => {w | b k < |X k w|}
  have hmeas (k) : MeasurableSet (A k) := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_eps i).abs
  have hind : iIndepFun X mu := by
    apply Erdos.Problem520.iIndepFun_finset_sum_of_pairwise_disjoint _ measurable_eps iIndepFun_eps
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro l hi hj
    simp only [S, Finset.mem_Ico] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hi.2.trans_le (pow_le_pow_right₀ hR.le h)).not_ge hj.1
    · exact (hj.2.trans_le (pow_le_pow_right₀ hR.le h)).not_ge hi.1
  have hindA : iIndepSet A mu := (iIndepSet_iff_meas_biInter hmeas).mpr fun I =>
    hind.measure_inter_preimage_eq_mul I (sets := fun i => {x : ℝ | b i < |x|})
      fun _ _ => measurableSet_lt measurable_const measurable_id.abs
  obtain ⟨d,had,hd⟩ := exists_between ha1
  let η := d/a - 1
  have hη : 0 < η := sub_pos.mpr ((one_lt_div ha).mpr had)
  have hda : (1+η)*a = d := by dsimp [η]; field_simp; ring
  obtain ⟨C,hC,hcmp⟩ := block_comparison hη
  have htlog : Tendsto (fun k : ℕ => ((k:ℝ)+1)*Real.log R) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hl
  have hzlim : Tendsto (logScale R) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp htlog).const_mul_atTop
        (by norm_num : (0:ℝ) < 2))
  let D := (Real.sqrt (2*Real.pi))⁻¹ / Real.log R
  have hD : 0 < D := by dsimp [D]; positivity
  have hbound : ∀ᶠ k : ℕ in atTop, D * (1/((k:ℝ)+1)) ≤ mu.real (A k) + C/m k := by
    filter_upwards [(hzlim.const_mul_atTop ha).eventually_ge_atTop 1,
      (hzlim.const_mul_atTop (sub_pos.mpr hd)).eventually_ge_atTop 1,
      htlog.eventually_ge_atTop 1] with k hx hw hlog
    have hcmp' := hcmp (R^k) (m k) (hm k) (a * logScale R k) hx
    rw [hnext, ← mul_assoc, hda] at hcmp'
    have hz : 0 ≤ logScale R k := Real.sqrt_nonneg _
    have hdz : 0 ≤ d * logScale R k := mul_nonneg (ha.trans had).le hz
    have hpdf := candidate_gaussianPDFReal_antitone_nonneg (by linarith : 0 ≤ d * logScale R k + 1)
      (by linarith : d * logScale R k + 1 ≤ logScale R k)
    apply le_trans _ (hpdf.trans ((candidate_gaussianReal_tail_ge_pdf _ hdz).trans hcmp'))
    dsimp only [gaussianPDFReal, logScale, D]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.sq_sqrt
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.log_nonneg hlog))]
    rw [show -(2 * Real.log (((k:ℝ)+1)*Real.log R))/2 =
      -Real.log (((k:ℝ)+1)*Real.log R) by ring, Real.exp_neg, Real.exp_log (by positivity)]
    rw [mul_inv_rev]
    exact le_of_eq (by ring)
  have hsum : (∑' k, mu (A k)) = ∞ := by
    by_contra hf
    have hs := ENNReal.summable_toReal hf
    have he : Summable (fun k => C/(m k:ℝ)) := by
      have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hR0.le) (inv_lt_one_of_one_lt₀ hR')
      convert hgeom.mul_left (C/(R-1:ℕ)) using 1
      ext k
      simp only [m, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]; ring
    have hh : Summable (fun k : ℕ => D * (1/((k:ℝ)+1))) := by
      apply (hs.add he).of_norm_bounded_eventually_nat
      filter_upwards [hbound] with k hk
      simpa only [Measure.real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ D * (1/((k:ℝ)+1)))] using hk
    have hh' := hh.mul_left D⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul] at hh'
    have : Summable (fun k : ℕ => 1/(k:ℝ)) := (summable_nat_add_iff 1).mp (by simpa using hh')
    exact Real.not_summable_one_div_natCast this
  have hfull := measure_limsup_eq_one hmeas hindA hsum
  have hall : ∀ᵐ w ∂mu, w ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hmeas)).mpr hfull
  exact hall.mono fun w hw => mem_limsup_iff_frequently_mem.mp hw

private lemma scale_power (R k : ℕ) :
    lilScale (R^k) = Real.sqrt (R^k : ℕ) * Real.sqrt (2*Real.log ((k:ℝ)*Real.log R)) := by
  simp only [lilScale, Nat.cast_pow, Real.log_pow]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

private lemma lower_fixed (c : ℝ) (hc : c < 1) :
    ∀ᵐ w ∂mu, ∃ᶠ n in atTop, c * lilScale n ≤ |walk n w| := by
  obtain ⟨a,hca,ha⟩ := exists_between (max_lt hc zero_lt_one)
  have hac := (le_max_left c 0).trans_lt hca
  have ha0 := (le_max_right c 0).trans_lt hca
  obtain ⟨h,hh⟩ := exists_nat_gt (max 1 ((2+c)/(a-c)))
  have hh1 : (1:ℝ) < h := (le_max_left ..).trans_lt hh
  have hh' := (div_lt_iff₀ (sub_pos.mpr hac)).mp ((le_max_right ..).trans_lt hh)
  let R := (h+1)^2
  have hhN : 1 < h := by exact_mod_cast hh1
  have hR : 1 < R := by dsimp [R]; nlinarith
  have hroot : Real.sqrt (R:ℝ) = (h:ℝ)+1 := by
    simp [R, Real.sqrt_sq (by positivity : 0 ≤ (h:ℝ)+1)]
  have holdroot : (h:ℝ) ≤ Real.sqrt ((R-1:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [Nat.cast_sub (by omega : 1 ≤ R)]
    simp only [R, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hp : Tendsto (fun k : ℕ => R^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hR
  have hp' : Tendsto (fun k : ℕ => R^(k+1)) atTop atTop := hp.comp (tendsto_add_atTop_nat 1)
  filter_upwards [upper_fixed 2 (by norm_num), block_crossings R hR ha0 ha] with w hup hcross
  apply hp'.frequently
  apply (hcross.and_eventually ((hp.eventually hup).and (eventually_gt_atTop 0))).mono
  rintro k ⟨hcross,hub,hk⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have hlog : Real.sqrt (2*Real.log ((k:ℝ)*Real.log R)) ≤ logScale R k := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    gcongr
    linarith
  let B := Real.sqrt (R^k : ℕ) * logScale R k
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hub' : |walk (R^k) w| ≤ 2*B := by
    rw [scale_power] at hub
    exact hub.trans (by dsimp [B]; gcongr)
  have hend : lilScale (R^(k+1)) = ((h:ℝ)+1)*B := by
    rw [scale_power, Nat.cast_add, Nat.cast_one]
    change Real.sqrt ((R^(k+1):ℕ):ℝ) * logScale R k = _
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), hroot]
    dsimp only [B]
    ring
  have hb : a*(h:ℝ)*B ≤ a * logScale R k * Real.sqrt (((R-1)*R^k:ℕ):ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    calc
      _ = (a*B)*(h:ℝ) := by ring
      _ ≤ (a*B)*Real.sqrt ((R-1:ℕ):ℝ) := mul_le_mul_of_nonneg_left holdroot (by positivity)
      _ = _ := by dsimp [B]; ring
  have hdiff : (∑ i ∈ Finset.Ico (R^k) (R^(k+1)), eps w i) =
      walk (R^(k+1)) w - walk (R^k) w := by
    have := Finset.sum_range_add_sum_Ico (fun i => eps w i)
      (pow_le_pow_right₀ hR.le (Nat.le_succ k))
    dsimp [walk]
    linarith
  rw [hdiff] at hcross
  rw [hend]
  have hcoef : c*((h:ℝ)+1) ≤ a*h-2 := by linarith
  linarith [mul_le_mul_of_nonneg_right hcoef hB, abs_sub (walk (R^(k+1)) w) (walk (R^k) w)]

/-- The two-sided scalar law of the iterated logarithm for the fair-coin walk. -/
theorem rademacher_walkLIL : ∀ᵐ w ∂mu, WalkLIL (coefficients w) := by
  obtain ⟨v, -, hv, hvlim⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  filter_upwards [rademacher_walkLIL_upper, ae_all_iff.mpr fun k => lower_fixed _ (hv k)]
    with w hu hl
  refine ⟨hu, fun c hc => ?_⟩
  obtain ⟨k,hk⟩ := ((tendsto_order.mp hvlim).1 c hc).exists
  apply (hl k).mono
  intro n hn
  rw [partialSum_coefficients]
  exact (mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _)).trans hn

/-- The sharp upper envelope on the binary interval. -/
theorem erdos524_upperEnvelope :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 :=
  binary_upperEnvelope_of_walkLIL rademacher_walkLIL

end Erdos.Problem524
