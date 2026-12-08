module

public import Erdos.Problem524.FiniteLindeberg
public import Erdos.Problem524.SmallBallInterface
public import Erdos.Problem1144.HarperCandidateGaussianMaxima

/-!
# Erdos/Problem524/GaussianProfileTail.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Erdos.Problem1144
open scoped NNReal

namespace Erdos.Problem524

/-- Two-sided tail for weighted distinct coordinates under a product law. -/
theorem product_linear_abs_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) {m n : ℕ} (q : Fin m → Fin n) (hq : Function.Injective q)
    (a : Fin m → ℝ) {V u : ℝ} (hV : ∑ i, (a i) ^ 2 ≤ V) (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n => ν).real
      {g | u ≤ |∑ i, a i * g (q i)|} ≤ 2 * Real.exp (-u^2/(2*V)) := by
  let G := Measure.pi fun _ : Fin n => ν
  let X := fun i (g : Fin n → ℝ) => a i * g (q i)
  let v := fun i => NNReal.mk ((a i) ^ 2) (sq_nonneg _)
  have hind : iIndepFun (fun (i : Fin n) (g : Fin n → ℝ) => g i) G :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi : iIndepFun X G := (hind.precomp hq).comp (fun i x => a i*x)
    (fun i => measurable_const_mul _)
  have h (i : Fin m) : HasSubgaussianMGF (X i) (v i) G := by
    have hp := measurePreserving_eval (fun _ : Fin n => ν) (q i)
    have hcoord := (HasSubgaussianMGF.id_map_iff hp.measurable.aemeasurable).1
      (hp.map_eq.symm ▸ hν)
    convert hcoord.const_mul (a i) using 1
    exact (mul_one (v i)).symm
  let S := fun g => ∑ i, X i g
  have hsum : HasSubgaussianMGF S (∑ i, v i) G :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (fun i _ => h i)
  have hV' : 0 ≤ V := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hV
  have H : HasSubgaussianMGF S (NNReal.mk V hV') G := {
    integrable_exp_mul := hsum.integrable_exp_mul
    mgf_le := fun t => (hsum.mgf_le t).trans (by
      apply Real.exp_le_exp.2
      gcongr
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      simpa [v] using hV) }
  have hsub : {g | u ≤ |S g|} = {g | u ≤ S g} ∪ {g | u ≤ -S g} := by
    ext g
    simp only [mem_ofPred_eq, mem_union]
    exact le_abs
  change G.real {g | u ≤ |S g|} ≤ _
  rw [hsub]
  apply (measureReal_union_le ..).trans
  rw [two_mul]
  exact add_le_add (H.measure_ge_le hu) (H.neg.measure_ge_le hu)

/-- Half-line truncation under any product of standard sub-Gaussian inputs. -/
theorem product_profile_tail_truncation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {T u : ℝ} (hT : 0 < T) (hu : 0 < u) :
    (Measure.pi fun _ : Fin n => ν).real
      {g | ∃ t ≥ T, u < |finiteGaussPoly n (fun i => sign i.val * g i) t|} ≤
      (n+1 : ℕ) * (2 * Real.exp (-u^2*T)) := by
  let G := Measure.pi fun _ : Fin n => ν
  let c := fun (g : Fin n → ℝ) k => if hk : k < n then g ⟨k,hk⟩ else 0
  let E := fun m => {g | u ≤ |∑ k ∈ Finset.range m, profileWeight sign n T k * c g k|}
  have he (m : ℕ) (hm : m ≤ n) : G.real (E m) ≤ 2 * Real.exp (-u^2*T) := by
    let q := Fin.castLE hm
    have heq (g : Fin n → ℝ) : (∑ k ∈ Finset.range m, profileWeight sign n T k * c g k) =
        ∑ i : Fin m, profileWeight sign n T i.val * g (q i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show c g i.val = g (q i) by simp only [c, i.isLt.trans_le hm, ↓reduceDIte]; rfl]
    have h := product_linear_abs_tail ν hν q (Fin.castLE_injective hm)
      (fun i => profileWeight sign n T i.val) (V := 1/(2*T)) (by
        rw [le_div_iff₀ (by positivity)]
        simpa only [← Fin.sum_univ_eq_sum_range] using profile_energy sign hsg hn (T := T) m) hu.le
    dsimp [E]
    simp_rw [heq]
    convert h using 3
    field_simp
  have sub : {g | ∃ t ≥ T, u < |finiteGaussPoly n (fun i => sign i.val * g i) t|} ⊆
      ⋃ m ∈ Finset.range (n+1), E m := by
    rintro g ⟨t,ht,hl⟩
    by_contra! hb
    simp only [mem_iUnion, not_exists] at hb
    have bound := profile_le_of_prefix_bounds (c g) sign n ht (u := u)
      (fun m hm => (lt_of_not_ge (hb m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))).le)
    apply hl.not_ge
    convert bound using 2
    rw [finiteGaussPoly, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [profileWeight, c, i.isLt]
    ring_nf
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le ..).trans ?_)
  exact (Finset.sum_le_sum (fun m hm => he m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)))).trans_eq
    (by simp)

/-- The finite Gaussian profile obeys the same half-line truncation estimate as
the signs. The endpoint sign mask is applied before evaluating the profile. -/
theorem finiteGaussPoly_tail_truncation (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {T u : ℝ} (hT : 0 < T) (hu : 0 < u) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      {g | ∃ t ≥ T, u < |finiteGaussPoly n (fun i => sign i.val * g i) t|} ≤
      (n+1 : ℕ) * (2 * Real.exp (-u^2*T)) :=
  product_profile_tail_truncation _
    (candidate_hasSubgaussianMGF_of_gaussianReal Measure.map_id le_rfl)
    sign hsg hn hT hu

end Erdos.Problem524
