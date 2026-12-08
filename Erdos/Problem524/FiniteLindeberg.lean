module

public import Mathlib.Analysis.SumIntegralComparisons
public import Erdos.Problem524.Basic
public import Erdos.Problem1144.HarperCandidateGaussianSmoothing
public import Erdos.Problem1144.RademacherConcentration

/-! Fourth-order version of the finite-coordinate replacement of Problem1144.
The test is the complement of the product of scalar box cutoffs. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Erdos.Problem1144
open scoped BigOperators ENNReal
namespace Erdos.Problem524

/-- Global fourth-derivative control gives the exact quartic error after
subtracting the cubic Taylor polynomial, for either sign of the input. -/
theorem quarticTaylorBound
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {C : ℝ}
    (hC : ∀ x, |iteratedDeriv 4 f x| ≤ C) (x : ℝ) :
    |f x - (f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 +
        (iteratedDeriv 3 f 0 / 6) * x ^ 3)| ≤
      C * |x| ^ 4 / 24 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : (0 : ℝ) ≠ x := Ne.symm hx
  have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) x) :=
    uniqueDiffOn_Icc (by simpa only [min_lt_max] using hx')
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) hx' hf.contDiffOn
  have hpoly : taylorWithinEval f 3 (uIcc (0 : ℝ) x) 0 x =
      f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 +
        (iteratedDeriv 3 f 0 / 6) * x ^ 3 := by
    rw [taylorWithinEval_succ f 2, taylorWithinEval_succ f 1, taylorWithinEval_succ f 0,
      taylor_within_zero_eval]
    norm_num only [Nat.reduceAdd]
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).contDiffAt (left_mem_uIcc),
      iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt (left_mem_uIcc),
      iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).contDiffAt (left_mem_uIcc)]
    simp only [iteratedDeriv_one, smul_eq_mul]
    norm_num
    ring
  rw [hpoly] at hz
  rw [hz, abs_div, abs_mul, abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC z) (pow_nonneg (abs_nonneg x) 4)) (by norm_num)

/-- The absolute fourth moment appearing in the one-coordinate replacement
is a finite universal constant. -/
theorem integrableGaussianFourth :
    Integrable (fun x : ℝ => |x| ^ 4) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) (4 : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal (4 : NNReal)
  simpa only [Real.norm_eq_abs, id_eq] using h.integrable_norm_pow (by norm_num : 4 ≠ 0)

/-- One actual Lindeberg replacement: a fair sign and a standard normal
have matching constant, linear, quadratic and cubic Taylor contributions. Only
their quartic errors survive. -/
theorem scalarReplacement
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {C D : ℝ}
    (hC : ∀ x, |iteratedDeriv 4 f x| ≤ C) (hD : ∀ x, |f x| ≤ D) :
    |(f 1 + f (-1)) / 2 - ∫ x, f x ∂gaussianReal 0 1| ≤
      (C / 24) * (1 + ∫ x : ℝ, |x| ^ 4 ∂gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let P : ℝ → ℝ := fun x => f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 +
        (iteratedDeriv 3 f 0 / 6) * x ^ 3
  have hfi : Integrable f γ := Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable
    D (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hD x)
  have hxi : Integrable (fun x : ℝ => x) γ := by
    have h : MemLp (id : ℝ → ℝ) 1 γ := memLp_id_gaussianReal (1 : NNReal)
    exact h.integrable (by norm_num)
  have hx2i : Integrable (fun x : ℝ => x ^ 2) γ := by
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal (2 : NNReal))
  have hx3i : Integrable (fun x : ℝ => x ^ 3) γ := by
    apply (integrable_norm_iff (by fun_prop)).mp
    simpa [Real.norm_eq_abs, abs_pow, γ] using candidate_integrable_gaussian_abs_cube
  have hxthird : (∫ x : ℝ, x ^ 3 ∂γ) = 0 := by
    have hmap : γ.map (fun x : ℝ => -x) = γ := by simp [γ, gaussianReal_map_neg]
    have h := integral_map (μ := γ) (φ := fun x : ℝ => -x)
      measurable_neg.aemeasurable (f := fun x : ℝ => x ^ 3) (by fun_prop)
    rw [hmap] at h
    simp only [Odd.neg_pow (by decide : Odd 3), integral_neg] at h
    linarith
  have hPi : Integrable P γ :=
    (((integrable_const _).add (hxi.const_mul _)).add (hx2i.const_mul _)).add (hx3i.const_mul _)
  have hxmean : (∫ x : ℝ, x ∂γ) = 0 := integral_id_gaussianReal
  have hxsecond : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at h
    simpa only [sub_zero, NNReal.coe_one] using h
  have hPmean : (∫ x, P x ∂γ) = f 0 + iteratedDeriv 2 f 0 / 2 := by
    dsimp only [P]
    rw [integral_add (f := fun x => f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2)
      (g := fun x => (iteratedDeriv 3 f 0 / 6) * x ^ 3)
      (((integrable_const _).add (hxi.const_mul _)).add (hx2i.const_mul _)) (hx3i.const_mul _),
      integral_const_mul (iteratedDeriv 3 f 0 / 6), hxthird,
      integral_add (f := fun x => f 0 + deriv f 0 * x)
        (g := fun x => (iteratedDeriv 2 f 0 / 2) * x ^ 2)
        ((integrable_const _).add (hxi.const_mul _)) (hx2i.const_mul _),
      integral_add (f := fun _ => f 0) (g := fun x => deriv f 0 * x)
        (integrable_const _) (hxi.const_mul _), integral_const,
      integral_const_mul, integral_const_mul, hxmean, hxsecond]
    simp
  have hR : |(f 1 + f (-1)) / 2 - (∫ x, P x ∂γ)| ≤ C / 24 := by
    have hp : (P 1 + P (-1)) / 2 = ∫ x, P x ∂γ := by rw [hPmean]; dsimp [P]; ring
    have h1 := quarticTaylorBound hf hC 1
    have hn := quarticTaylorBound hf hC (-1)
    change |f 1 - P 1| ≤ C * |(1 : ℝ)| ^ 4 / 24 at h1
    change |f (-1) - P (-1)| ≤ C * |(-1 : ℝ)| ^ 4 / 24 at hn
    norm_num at h1 hn
    rw [← hp]
    calc
      _ = |(f 1 - P 1) + (f (-1) - P (-1))| / 2 := by
        have he : (f 1 + f (-1)) / 2 - (P 1 + P (-1)) / 2 =
            ((f 1 - P 1) + (f (-1) - P (-1))) / 2 := by ring
        rw [he, abs_div]
        norm_num
      _ ≤ (|f 1 - P 1| + |f (-1) - P (-1)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ C / 24 := by linarith
  have hG : |(∫ x, f x ∂γ) - ∫ x, P x ∂γ| ≤
      (C / 24) * ∫ x : ℝ, |x| ^ 4 ∂γ := by
    rw [← integral_sub hfi hPi]
    calc
      _ ≤ ∫ x, |f x - P x| ∂γ := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (C / 24) * |x| ^ 4 ∂γ := by
        apply integral_mono (hfi.sub hPi).abs
          (integrableGaussianFourth.const_mul _)
        intro x
        exact (quarticTaylorBound hf hC x).trans_eq (by ring)
      _ = _ := integral_const_mul _ _
  have h := abs_sub_le ((f 1 + f (-1)) / 2) (∫ x, P x ∂γ) (∫ x, f x ∂γ)
  rw [abs_sub_comm (∫ x, P x ∂γ)] at h
  dsimp only [γ] at hR hG h
  nlinarith

private def candidatePiSplit {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).trans
    MeasurableEquiv.prodComm

private theorem candidate_pi_integral_split {n : ℕ}
    (M : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ)
    (hF : Measurable F) {D : ℝ} (hD : ∀ x, |F x| ≤ D) :
    (∫ x, F x ∂Measure.pi M) =
      ∫ w, ∫ t, F (i.insertNth t w) ∂M i
        ∂Measure.pi (fun j : Fin n => M (i.succAbove j)) := by
  let e := candidatePiSplit i
  have hp : MeasurePreserving e (Measure.pi M)
      ((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) :=
    (measurePreserving_piFinSuccAbove M i).trans Measure.measurePreserving_swap
  have hm : Measurable (fun z => F (e.symm z)) := hF.comp e.symm.measurable
  have hi : Integrable (fun z => F (e.symm z))
      ((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) :=
    Integrable.of_bound hm.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hD (e.symm z))
  calc
    _ = ∫ z, F (e.symm z) ∂((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) := by
      simpa only [e.symm_apply_apply] using hp.integral_comp' (fun z => F (e.symm z))
    _ = _ := integral_prod _ hi

/-- One coordinate of an actual finite product is replaced using the proved
scalar Taylor estimate, and all other independent coordinates are integrated
out. The only test hypotheses are measurability, boundedness and C⁴ sections. -/
theorem coordinateReplacement {n : ℕ}
    (M : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (i : Fin (n + 1)) (hMi : M i = candidateRademacherLaw)
    (F : (Fin (n + 1) → ℝ) → ℝ) (hF : Measurable F) {C D : ℝ}
    (hD : ∀ x, |F x| ≤ D)
    (hC4 : ∀ v, ContDiff ℝ 4 (fun t => F (Function.update v i t)))
    (hC : ∀ v t, |iteratedDeriv 4 (fun s => F (Function.update v i s)) t| ≤ C) :
    |(∫ x, F x ∂Measure.pi M) -
      ∫ x, F x ∂Measure.pi (Function.update M i (gaussianReal 0 1))| ≤
      (C / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
  classical
  let M' := Function.update M i (gaussianReal 0 1)
  let R : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n => M (i.succAbove j)
  let e := candidatePiSplit i
  have : ∀ j, IsProbabilityMeasure (M' j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [M', Function.update_self] using
        (inferInstance : IsProbabilityMeasure (gaussianReal 0 1))
    · simpa [M', hj] using (inferInstance : IsProbabilityMeasure (M j))
  have hrest : Measure.pi (fun j : Fin n => M' (i.succAbove j)) = R := by
    congr 1
    funext j
    simp [M', i.succAbove_ne j]
  have hsource := candidate_pi_integral_split M i F hF hD
  have htarget := candidate_pi_integral_split M' i F hF hD
  rw [hrest] at htarget
  simp only [M', Function.update_self] at htarget
  rw [hMi] at hsource
  have hi (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable (fun z : (Fin n → ℝ) × ℝ => F (e.symm z)) (R.prod ν) :=
    Integrable.of_bound (hF.comp e.symm.measurable).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hD (e.symm z))
  have hiR : Integrable (fun w => ∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) R :=
    (hi candidateRademacherLaw).integral_prod_left
  have hiG : Integrable (fun w => ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1) R :=
    (hi (gaussianReal 0 1)).integral_prod_left
  have hpoint (w : Fin n → ℝ) :
      |(∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) -
        ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1| ≤
      (C / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
    rw [candidate_integral_rademacher]
    have heq : (fun t => F (Function.update (i.insertNth 0 w) i t)) =
        (fun t => F (i.insertNth t w)) := by simp only [Fin.update_insertNth]
    apply scalarReplacement
      (f := fun t => F (i.insertNth t w)) (C := C) (D := D)
    · simpa only [heq] using hC4 (i.insertNth 0 w)
    · intro t
      simpa only [heq] using hC (i.insertNth 0 w) t
    · exact fun t => hD _
  rw [hsource, htarget]
  change |(∫ w, _ ∂R) - ∫ w, _ ∂R| ≤ _
  rw [← integral_sub hiR hiG]
  calc
    _ ≤ ∫ w, |(∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) -
        ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1| ∂R := abs_integral_le_integral_abs
    _ ≤ ∫ _w, (C / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) ∂R :=
      integral_mono (hiR.sub hiG).abs (integrable_const _) hpoint
    _ = _ := by simp

/-- Full finite-product Lindeberg replacement with the sum of the actual
coordinate fourth-derivative bounds. No Gaussian comparison or event estimate
is hidden in the hypotheses. -/
theorem finiteReplacement {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (C : Fin n → ℝ) {D : ℝ}
    (hD : ∀ x, |F x| ≤ D)
    (hC4 : ∀ i v, ContDiff ℝ 4 (fun t => F (Function.update v i t)))
    (hC : ∀ i v t, |iteratedDeriv 4 (fun s => F (Function.update v i s)) t| ≤ C i) :
    |(∫ x, F x ∂Measure.pi (fun _ : Fin n => candidateRademacherLaw)) -
      ∫ x, F x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)| ≤
      ((∑ i, C i) / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
  classical
  cases n with
  | zero =>
      have hmeas : (fun _ : Fin 0 => candidateRademacherLaw) =
          (fun _ : Fin 0 => gaussianReal 0 1) := funext fun i => Fin.elim0 i
      rw [hmeas]
      simp
  | succ n =>
      let M : ℕ → Fin (n + 1) → Measure ℝ := fun k i =>
        if (i : ℕ) < k then gaussianReal 0 1 else candidateRademacherLaw
      have hM (k : ℕ) : ∀ i, IsProbabilityMeasure (M k i) := by
        intro i
        dsimp [M]
        split <;> infer_instance
      let E : ℕ → ℝ := fun k => ∫ x, F x ∂Measure.pi (M k)
      let c : ℕ → ℝ := fun k => if hk : k < n + 1 then C ⟨k, hk⟩ else 0
      have hzero : M 0 = fun _ => candidateRademacherLaw := by funext i; simp [M]
      have hlast : M (n + 1) = fun _ => gaussianReal 0 1 := by
        funext i
        simp [M, i.isLt]
      have hstep (k : ℕ) (hk : k < n + 1) :
          |E k - E (k + 1)| ≤ (c k / 24) *
            (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
        let i : Fin (n + 1) := ⟨k, hk⟩
        have hki : M k i = candidateRademacherLaw := by simp [M, i]
        have hupdate : M (k + 1) = Function.update (M k) i (gaussianReal 0 1) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [M, i]
          · have hjk : (j : ℕ) ≠ k := by
              intro h
              exact hj (Fin.ext h)
            simp [M, hj, show ((j : ℕ) < k + 1) ↔ (j : ℕ) < k by omega]
        have h := coordinateReplacement (M k) i hki F hF hD
          (hC4 i) (hC i)
        simpa only [E, hupdate, c, dite_eq_left hk, i] using h
      have hsum : (∑ k ∈ Finset.range (n + 1), c k) = ∑ i, C i := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [c]
        rw [dite_eq_left i.isLt]
      rw [← hzero, ← hlast]
      change |E 0 - E (n + 1)| ≤ _
      · rw [← Finset.sum_range_sub' E (n + 1)]
        calc
          _ ≤ ∑ k ∈ Finset.range (n + 1), |E k - E (k + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (n + 1), (c k / 24) *
              (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
            apply Finset.sum_le_sum
            intro k hk
            exact hstep k (Finset.mem_range.mp hk)
          _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, hsum]

private theorem candidate_compactSupport_iteratedDeriv
    {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- A fixed smooth bump has one constant controlling its first four
derivatives. This constant depends only on the two radii. -/
theorem bumpDerivativeBound (b : ContDiffBump (0 : ℝ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k ≤ 4, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k := by
  have hex : ∀ k : Fin 5, ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv (k : ℕ) b t| ≤ C := by
    intro k
    have hc : Continuous (iteratedDeriv (k : ℕ) b) :=
      (b.contDiff : ContDiff ℝ (k : ℕ) b).continuous_iteratedDeriv' _
    simpa only [Real.norm_eq_abs] using
      (candidate_compactSupport_iteratedDeriv b.hasCompactSupport
        (k : ℕ)).exists_bound_of_continuous hc
  choose C hC using hex
  let B : ℝ := 1 + ∑ k : Fin 5, max 0 (C k)
  have hB : 1 ≤ B := by
    have hs : 0 ≤ ∑ k : Fin 5, max 0 (C k) := Finset.sum_nonneg fun _ _ => le_max_left _ _
    dsimp [B]
    linarith
  refine ⟨B, hB, ?_⟩
  intro k hk t
  by_cases hk0 : k = 0
  · subst k
    simpa only [iteratedDeriv_zero, pow_zero, abs_of_nonneg b.nonneg] using b.le_one (x := t)
  · let j : Fin 5 := ⟨k, by omega⟩
    have hj : C j ≤ B := by
      have hsum := Finset.single_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin 5))) =>
        le_max_left 0 (C l)) (Finset.mem_univ j)
      dsimp only [B]
      exact (le_max_right 0 (C j)).trans (hsum.trans (by linarith))
    exact (hC j t).trans (hj.trans (le_self_pow₀ hB hk0))

/-- The fourth derivative in any affine direction has a quartic `l¹` bound.
There is no factor exponential in the number of selected coordinates. -/
theorem smoothBoxSectionBound {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ k ≤ 4, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k)
    (J : Finset ι) (z a : ι → ℝ) (t : ℝ) :
    |iteratedDeriv 4 (fun s => candidateAbsoluteMaxSmooth b J (fun i => z i + a i * s)) t| ≤
      B ^ 4 * (∑ i ∈ J, |a i|) ^ 4 := by
  have hf (i : ι) : ContDiff ℝ 4 (fun s => b (z i + a i * s)) :=
    b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hd (i : ι) (k : ℕ) (hk : k ≤ 4) (s : ℝ) :
      |iteratedDeriv k (fun t => b (z i + a i * t)) s| ≤ (B * |a i|) ^ k := by
    have hc : ContDiff ℝ k (fun t => b (z i + t)) :=
      b.contDiff.comp (contDiff_const.add contDiff_id)
    rw [iteratedDeriv_comp_const_mul hc (a i), iteratedDeriv_comp_const_add,
      abs_mul, abs_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hb k hk _) (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  have h := candidate_iteratedDeriv_prod_bound J
    (fun i s => b (z i + a i * s)) (fun i => B * |a i|)
    (fun i => mul_nonneg (by linarith) (abs_nonneg _)) 4
    (fun i _ => hf i) (fun i _ => hd i) 4 le_rfl t
  change |iteratedDeriv 4 (fun s => 1 - ∏ i ∈ J, b (z i + a i * s)) t| ≤ _
  rw [iteratedDeriv_const_sub (by norm_num), iteratedDeriv_neg, abs_neg]
  simpa only [← Finset.mul_sum, mul_pow] using h

private theorem candidate_linearForm_update {n : ℕ}
    (a v : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    (∑ p, a p * Function.update v j t p) =
      (∑ p ∈ Finset.univ.erase j, a p * v p) + a j * t := by
  classical
  have he : (fun p => a p * Function.update v j t p) =
      Function.update (fun p => a p * v p) j (a j * t) := by
    funext p
    by_cases hp : p = j
    · subst p
      simp
    · simp [hp]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

theorem smoothBoxReplacement
    {n : ℕ} {ι : Type*} (b : ContDiffBump (0 : ℝ)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ k ≤ 4, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k)
    (J : Finset ι) (a : Fin n → ι → ℝ) :
    let F : (Fin n → ℝ) → ℝ := fun v =>
      candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
    |(∫ v, F v ∂Measure.pi (fun _ : Fin n => candidateRademacherLaw)) -
      ∫ v, F v ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)| ≤
      (B ^ 4 / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) *
        ∑ p, (∑ i ∈ J, |a p i|) ^ 4 := by
  classical
  dsimp only
  let F : (Fin n → ℝ) → ℝ := fun v =>
    candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
  have hF : Measurable F := by
    unfold F candidateAbsoluteMaxSmooth
    apply measurable_const.sub
    apply Finset.measurable_prod
    intro i _
    exact (b.contDiff : ContDiff ℝ 4 b).continuous.measurable.comp
      (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p))
  have hD : ∀ v, |F v| ≤ 1 := by
    intro v
    have h := candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p, a p i * v p)
    exact (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  have hsection (j : Fin n) (v : Fin n → ℝ) :
      (fun t => F (Function.update v j t)) =
        (fun t => candidateAbsoluteMaxSmooth b J
          (fun i => (∑ p ∈ Finset.univ.erase j, a p i * v p) + a j i * t)) := by
    funext t
    unfold F
    congr 1
    funext i
    exact candidate_linearForm_update (fun p => a p i) v j t
  have hC4 (j : Fin n) (v : Fin n → ℝ) :
      ContDiff ℝ 4 (fun t => F (Function.update v j t)) := by
    rw [hsection]
    unfold candidateAbsoluteMaxSmooth
    apply contDiff_const.sub
    apply contDiff_prod
    intro i _
    exact b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hC (j : Fin n) (v : Fin n → ℝ) (t : ℝ) :
      |iteratedDeriv 4 (fun s => F (Function.update v j s)) t| ≤
        B ^ 4 * (∑ i ∈ J, |a j i|) ^ 4 := by
    rw [hsection]
    exact smoothBoxSectionBound b hB hb J _ _ t
  have h := finiteReplacement F hF
    (fun j => B ^ 4 * (∑ i ∈ J, |a j i|) ^ 4) hD hC4 hC
  rw [← Finset.mul_sum] at h
  exact h.trans_eq (by ring)


/-- Any ordered selection of distinct coordinates, including a reindexed fresh
block, has the source law of the replacement theorem. -/
theorem signBlockLaw {n : ℕ} (q : Fin n → ℕ) (hq : Function.Injective q) :
    MeasurePreserving (fun w i => eps w (q i)) mu
      (Measure.pi fun _ : Fin n => candidateRademacherLaw) := by
  have hm (i : Fin n) := measurable_eps (q i)
  refine ⟨Measurable.of_eval hm, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).mp
    (iIndepFun_eps.precomp hq)]
  congr 1
  funext i
  change mu.map (boolSign ∘ (fun w => w (q i))) = _
  have he : Measurable (fun w : Omega => w (q i)) := measurable_pi_apply _
  rw [← Measure.map_map (measurable_of_finite boolSign) he, map_eval_mu]
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  by_cases hp : (1 : ℝ) ∈ A <;> by_cases hn : (-1 : ℝ) ∈ A <;>
    simp [coin, boolSign, candidateRademacherLaw, Set.indicator, Set.preimage, hp, hn, add_comm]

/-- A closed box event pulled back along a finite array of linear forms. -/
def linearBox {n : ℕ} {ι : Type*} (J : Finset ι) (a : Fin n → ι → ℝ) (r : ℝ) :
    Set (Fin n → ℝ) := {v | ∀ i ∈ J, |∑ p, a p i * v p| ≤ r}

/-- With a fixed relative margin the constant is independent of the mesh, the
number of coefficients, and the array. Divide the array by the desired radius. -/
theorem linearBoxComparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {ι : Type} (J : Finset ι) (a : Fin n → ι → ℝ),
      let R := Measure.pi (fun _ : Fin n => candidateRademacherLaw)
      let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      let e := C * ∑ p, (∑ i ∈ J, |a p i|) ^ 4
      R.real (linearBox J a 1) ≤ G.real (linearBox J a (1+η)) + e ∧
      G.real (linearBox J a 1) ≤ R.real (linearBox J a (1+η)) + e := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 1+η, zero_lt_one, by linarith⟩
  obtain ⟨B,hB,hb⟩ := bumpDerivativeBound b
  let C := B ^ 4 / 24 * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n ι J a R G e
  let f := fun v : Fin n → ℝ => candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
  have hm (i : ι) : Measurable (fun v : Fin n → ℝ => ∑ p, a p i * v p) :=
    Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p)
  have hbox (r : ℝ) : MeasurableSet (linearBox J a r) := by
    simp only [linearBox, ofPred_forall]
    exact MeasurableSet.biInter J.countable_toSet fun i _ =>
      measurableSet_le (continuous_abs.measurable.comp (hm i)) measurable_const
  have hf : Measurable f := measurable_const.sub (Finset.measurable_prod _ fun i _ =>
    (b.contDiff : ContDiff ℝ 4 b).continuous.measurable.comp (hm i))
  have bounds (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P] :
      P.real (linearBox J a 1) ≤ 1 - ∫ v, f v ∂P ∧
        1 - ∫ v, f v ∂P ≤ P.real (linearBox J a (1+η)) := by
    have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v => by
        have h := candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p, a p i * v p)
        exact (abs_of_nonneg h.1).le.trans h.2)
    have hd : (∫ v, 1 - f v ∂P) = 1 - ∫ v, f v ∂P := by
      rw [integral_sub (integrable_const _) hi]
      simp
    rw [← integral_indicator_one (hbox 1), ← integral_indicator_one (hbox (1+η)), ← hd]
    constructor
    · apply integral_mono ((integrable_const _).indicator (hbox 1)) ((integrable_const _).sub hi)
      intro v
      simp only [Pi.sub_apply]
      by_cases h : v ∈ linearBox J a 1
      · rw [indicator_of_mem h, show f v = 0 from
          candidateAbsoluteMaxSmooth_eq_zero b J _ h, sub_zero]
        exact le_rfl
      · rw [indicator_of_notMem h]
        exact sub_nonneg.mpr (candidateAbsoluteMaxSmooth_mem_Icc b J _).2
    · apply integral_mono ((integrable_const _).sub hi)
        ((integrable_const _).indicator (hbox (1+η)))
      intro v
      simp only [Pi.sub_apply]
      by_cases h : v ∈ linearBox J a (1+η)
      · rw [indicator_of_mem h]
        exact sub_le_self _ (candidateAbsoluteMaxSmooth_mem_Icc b J _).1
      · rw [indicator_of_notMem h]
        simp only [linearBox, mem_ofPred_eq, not_forall, not_le] at h
        obtain ⟨i, hi, hgt⟩ := h
        rw [show f v = 1 from candidateAbsoluteMaxSmooth_eq_one b J _ ⟨i, hi, hgt.le⟩]
        simp
  have swap := smoothBoxReplacement b hB hb J a
  change |(∫ v, f v ∂R) - ∫ v, f v ∂G| ≤ e at swap
  have hR := bounds R
  have hG := bounds G
  constructor <;> linarith [(abs_le.mp swap).1, (abs_le.mp swap).2, hR.1, hR.2, hG.1, hG.2]

/-- The numerical fourth-order budget for normalized mesh columns.
Scaling a fixed bump by the threshold amounts to scaling the columns by its inverse. -/
theorem meshQuarticBudget {n : ℕ} (hn : 0 < n) {ι : Type*}
    (J : Finset ι) (a : Fin n → ι → ℝ) {B : ℝ}
    (h : ∀ p i, i ∈ J → |a p i| ≤ B / Real.sqrt n) :
    (∑ p, (∑ i ∈ J, |a p i|) ^ 4) ≤ ((J.card : ℝ) * B) ^ 4 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _p : Fin n, ((J.card : ℝ) * (B / Real.sqrt n)) ^ 4 := by
      apply Finset.sum_le_sum
      intro p _
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) _ 4
      simpa using Finset.sum_le_sum (s := J) (h p)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, div_pow, show Real.sqrt (n:ℝ)^4 = (n:ℝ)^2 by
        rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hn'.le]]
      field_simp

/-- Alternating finite exponential Gram entries have absolute value at most 1/n.
Here q = exp(-(s+t)/n), including q = 1 at coincident endpoint times zero. -/
theorem crossGram_bound (n : ℕ) {q : ℝ} (hq : q ∈ Icc 0 1) :
    |(∑ k ∈ Finset.range n, (-q)^(k+1)) / n| ≤ 1 / n := by
  have bounds (m : ℕ) : (∑ k ∈ Finset.range m, (-q)^(k+1)) ∈ Icc (-1) 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, pow_one, pow_succ (-q) (_+1), ← Finset.sum_mul]
      constructor <;> nlinarith [ih.1, ih.2, hq.1, hq.2,
        mul_nonneg hq.1 (neg_nonneg.mpr ih.2), mul_nonneg hq.1 (by linarith [ih.1] :
          0 ≤ (∑ k ∈ Finset.range m, (-q)^(k+1)) + 1)]
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨(bounds n).1, (bounds n).2.trans zero_le_one⟩)
    (Nat.cast_nonneg n)

/-- Right-endpoint Gram approximation, including the removable singularity at v=0. -/
theorem withinGram_bound {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 ≤ v) :
    let K := ∫ x in (0:ℝ)..1, Real.exp (-v*x)
    let R := (∑ k ∈ Finset.range n, Real.exp (-v * ((k+1)/n))) / n
    K - R ∈ Icc 0 ((1-Real.exp (-v))/n) := by
  dsimp only
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let f := fun x : ℝ => Real.exp (-v * (x/n))
  have hanti : Antitone f := fun x y hxy => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hxy hn'.le) (neg_nonpos.mpr hv))
  have h1 := (hanti.antitoneOn _).sum_le_integral (x₀ := 0) (a := n)
  have h2 := (hanti.antitoneOn _).integral_le_sum (x₀ := 0) (a := n)
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h1 h2
  have hi : (∫ x in (0:ℝ)..n, f x) = n * ∫ x in (0:ℝ)..1, Real.exp (-v*x) := by
    simpa [f, hn'.ne'] using intervalIntegral.integral_comp_div
      (a := (0:ℝ)) (b := (n:ℝ)) (fun x : ℝ => Real.exp (-v*x)) hn'.ne'
  have ends := (Finset.sum_range_succ' (fun k : ℕ => f k) n).symm.trans
    (Finset.sum_range_succ (fun k : ℕ => f k) n)
  simp only [Nat.cast_add, Nat.cast_one] at ends
  have h0 : f 0 = 1 := by simp [f]
  have hend : f n = Real.exp (-v) := by simp [f, hn'.ne']
  rw [Nat.cast_zero, h0, hend] at ends
  rw [hi] at h1 h2
  change 0 ≤ _ - (∑ k ∈ Finset.range n, f (k+1))/n ∧ _ - _ ≤ _
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hn').mpr (by linarith)
  · apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

/-- The right Riemann sum for the decreasing exponential has no endpoint loss. -/
private theorem exp_sum_bound (m : ℕ) (d : ℝ) :
    (∑ k ∈ Finset.range m, Real.exp (-d * (k+1))) * d ≤ 1 - Real.exp (-d * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d)
      (Real.exp_pos (-d * (m+1))).le
    rw [← Real.exp_add, show -d * ((m:ℝ)+1) + d = -d*m by ring] at h
    linarith

/-- A signed row of the endpoint profile. Coordinate 0 has polynomial degree 1. -/
noncomputable def profileWeight (sign : ℕ → ℝ) (n : ℕ) (T : ℝ) (k : ℕ) :=
  sign k * Real.exp (-(T / n) * (k+1)) / Real.sqrt n

/-- The squared row weights on any prefix obey the right-endpoint integral bound. -/
theorem profile_energy (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {T : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range m, profileWeight sign n T k ^ 2) * (2*T) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he (k : ℕ) : profileWeight sign n T k ^ 2 =
      Real.exp (-(2*T / n) * (k+1)) / n := by
    have hs : sign k ^ 2 = 1 := by rw [← sq_abs, hsg]; norm_num
    rw [profileWeight, div_pow, mul_pow, hs, one_mul, Real.sq_sqrt hn'.le,
      pow_two, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [← Finset.sum_div, div_mul_eq_mul_div, mul_div_assoc]
  exact (exp_sum_bound m (2*T/n)).trans (sub_le_self _ (Real.exp_pos _).le)

private theorem profile_prefix_tail (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {T u : ℝ} (hu : 0 < u) (m : ℕ) :
    mu.real {w | u < |epsLinearForm (Finset.range m) (profileWeight sign n T) w|} ≤
      2 * Real.exp (-(u^2)*T) := by
  cases m with
  | zero => simp [epsLinearForm, hu.not_gt, Real.exp_nonneg]
  | succ m =>
    let a := profileWeight sign n T
    let s := Finset.range (m+1)
    let V := ∑ k ∈ s, a k ^ 2
    have ha : a 0 ≠ 0 := by
      have hs := hsg 0
      have hs' : sign 0 ≠ 0 := by intro h; simp [h] at hs
      dsimp [a, profileWeight]
      positivity
    have hv : 0 < V := (sq_pos_of_ne_zero ha).trans_le (Finset.single_le_sum
      (fun k (_ : k ∈ s) => sq_nonneg (a k)) (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
    have he := profile_energy sign hsg hn (T := T) (m+1)
    change V * (2*T) ≤ 1 at he
    have htail : Real.exp (-u^2/(2*V)) ≤ Real.exp (-(u^2)*T) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg u)]
    let P := {w | u ≤ epsLinearForm s a w}
    let Q := {w | u ≤ ∑ k ∈ s, -(a k) * eps w k}
    have hsub : {w | u < |epsLinearForm s a w|} ⊆ P ∪ Q := by
      intro w hw
      change u < |epsLinearForm s a w| at hw
      rcases lt_abs.mp hw with h|h
      · exact Or.inl h.le
      · right
        simpa [Q, epsLinearForm, ← Finset.sum_neg_distrib, neg_mul] using h.le
    calc
      _ ≤ mu.real P + mu.real Q := (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ _ := by linarith [(measure_epsLinearForm_ge_le s a hu.le).trans htail,
        (measure_weighted_eps_neg_sum_ge_le s a hu.le).trans htail]

/-- The Abel step for truncation is pathwise and applies to either coefficient law. -/
theorem profile_le_of_prefix_bounds_of_length (c sign : ℕ → ℝ) (n M : ℕ) {T t u : ℝ} (ht : T ≤ t)
    (h : ∀ m ≤ M, |∑ k ∈ Finset.range m, profileWeight sign n T k * c k| ≤ u) :
    |∑ k ∈ Finset.range M, profileWeight sign n t k * c k| ≤ u := by
  let b := fun k : ℕ => profileWeight sign n T (k-1) * c (k-1)
  let x := Real.exp (-(t-T)/n)
  have hmax := abs_poly_le_of_partial_bound b M (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
    (x := x) (B := u) (fun m hm => by simpa [partialSum, b] using h m hm)
  convert hmax using 2
  unfold poly
  apply Finset.sum_congr rfl
  intro k _
  simp only [b, Nat.add_sub_cancel, profileWeight, x, ← Real.exp_nat_mul]
  rw [show -(t/(n:ℝ))*((k:ℝ)+1) =
    -(T/n)*(k+1) + (↑(k+1 : ℕ):ℝ)*(-(t-T)/n) by push_cast; ring, Real.exp_add]
  ring

/-- The Abel step for truncation is pathwise and applies to either coefficient law. -/
theorem profile_le_of_prefix_bounds (c sign : ℕ → ℝ) (n : ℕ) {T t u : ℝ} (ht : T ≤ t)
    (h : ∀ m ≤ n, |∑ k ∈ Finset.range m, profileWeight sign n T k * c k| ≤ u) :
    |∑ k ∈ Finset.range n, profileWeight sign n t k * c k| ≤ u :=
  profile_le_of_prefix_bounds_of_length c sign n n ht h

/-- Uniform truncation on the entire half-line. With T = δ⁻² log⁴ n and u = ηδ
the bound is 2(n+1) exp(-η² log⁴ n), for either endpoint. -/
theorem profile_tail_truncation (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {T u : ℝ} (hu : 0 < u) :
    mu.real {w | ∃ t ≥ T, u < |epsLinearForm (Finset.range n) (profileWeight sign n t) w|} ≤
      (n+1 : ℕ) * (2 * Real.exp (-(u^2)*T)) := by
  let E := fun m => {w | u < |epsLinearForm (Finset.range m) (profileWeight sign n T) w|}
  apply (measureReal_mono (μ := mu) (s₂ := ⋃ m ∈ Finset.range (n+1), E m) ?_
    (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  · rintro w ⟨t, ht, hlarge⟩
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    apply hlarge.not_ge
    apply profile_le_of_prefix_bounds _ sign n ht
    intro m hm
    exact le_of_not_gt (h m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  · calc
      _ ≤ ∑ _m ∈ Finset.range (n+1), 2 * Real.exp (-(u^2)*T) :=
        Finset.sum_le_sum fun m _ => profile_prefix_tail sign hsg hn hu m
      _ = _ := by simp

end Erdos.Problem524
