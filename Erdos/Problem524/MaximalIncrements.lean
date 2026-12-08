module

public import Erdos.Problem524.ReflectionMaximal
public import Erdos.Problem524.TwoEndpointTransfer

/-!
# Erdos/Problem524/MaximalIncrements.lean
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set Erdos.Problem1144
open scoped Function

namespace Erdos.Problem524

/-- Lévy's reflection inequality for deterministic, possibly unequal sign weights.
The first crossing index is unchanged by flipping all later signs. -/
theorem weighted_walk_maximal (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    mu.real {w | ∃ k ≤ n, u ≤ |epsLinearForm (Finset.range k) a w|} ≤
      2 * mu.real {w | u ≤ |epsLinearForm (Finset.range n) a w|} := by
  classical
  let S := fun k => epsLinearForm (Finset.range k) a
  apply maximal_of_reflections mu S (fun _ => measurable_epsLinearForm ..)
  intro k hk
  let f := flipMask (fun j => decide (k ≤ j))
  have keep (w : Omega) {j : ℕ} (hj : j ≤ k) : S j (f w) = S j w := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : ¬ k ≤ i := not_le.mpr ((Finset.mem_range.1 hi).trans_le hj)
    simp [f, eps, flipMask, h]
  have flip (w : Omega) : S n (f w) + S n w = 2*S k w := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold S epsLinearForm
    rw [Finset.sum_range_add, Finset.sum_range_add]
    have hp := keep w (j := k) le_rfl
    change (∑ i ∈ Finset.range k, a i * eps (f w) i) = _ at hp
    rw [hp]
    have ht : ∀ j, eps (f w) (k+j) = -eps w (k+j) := by
      intro j
      cases h : w (k+j) <;> simp [f, flipMask, eps, h]
    simp_rw [ht, mul_neg, Finset.sum_neg_distrib]
    dsimp [S, epsLinearForm]
    ring
  exact ⟨f, measurePreserving_flipMask _, keep, flip⟩

/-- A dimension-free maximal Hoeffding bound, with no union factor for prefix length. -/
theorem weighted_walk_maximal_tail (a : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {w | ∃ k ≤ n, u ≤ |epsLinearForm (Finset.range k) a w|} ≤
      4 * Real.exp (-u^2 / (2 * ∑ i ∈ Finset.range n, a i ^ 2)) := by
  let s := Finset.range n
  have eqn : {w | u ≤ |epsLinearForm s a w|} =
      {w | u ≤ epsLinearForm s a w} ∪ {w | u ≤ ∑ i ∈ s, -(a i)*eps w i} := by
    ext w
    simp only [neg_mul, Finset.sum_neg_distrib, mem_ofPred_eq, mem_union, epsLinearForm]
    exact le_abs
  have h := weighted_walk_maximal a n u
  change _ ≤ 2*mu.real {w | u ≤ |epsLinearForm s a w|} at h
  rw [eqn] at h
  apply h.trans
  linarith [measureReal_union_le (μ := mu) {w | u ≤ epsLinearForm s a w}
    {w | u ≤ ∑ i ∈ s, -(a i)*eps w i}, measure_epsLinearForm_ge_le s a hu,
    measure_weighted_eps_neg_sum_ge_le s a hu]

/-- Exponential maximal control on a whole window of degrees with an arbitrary
starting index. Both endpoints and every spatial test point are covered. -/
theorem poly_increment_window_tail (m n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {w | ∃ h ≤ n, ∃ x ∈ Icc (-1:ℝ) 1,
      u < |poly (coefficients w) (m+h) x - poly (coefficients w) m x|} ≤
      8 * Real.exp (-u^2/(2*n)) := by
  let shift := fun (w : Omega) (i : ℕ) => w (m+i)
  have hm (i : ℕ) : Measurable (fun w : Omega => shift w i) := measurable_pi_apply _
  have law : MeasurePreserving shift mu mu := by
    refine ⟨Measurable.of_eval hm, ?_⟩
    have hi := iIndepFun_coordinates.precomp (g := fun i => m+i) (fun _ _ => Nat.add_left_cancel)
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hi]
    change Measure.infinitePi (fun i => mu.map (fun w => w (m+i))) = _
    simp_rw [map_eval_mu]
    rfl
  let H := fun a : ℕ → ℝ => {w | ∃ k ≤ n, u ≤ |epsLinearForm (Finset.range k) a w|}
  let a := fun j : ℕ => (-1:ℝ)^(j+1)
  have hmeas (b : ℕ → ℝ) : MeasurableSet (H b) := by
    simp only [H, ofPred_exists]
    exact .iUnion fun k => (MeasurableSet.const _).inter
      (measurableSet_le measurable_const (measurable_epsLinearForm ..).abs)
  let U := H (fun _ => 1) ∪ H a
  have sub : {w | ∃ h ≤ n, ∃ x ∈ Icc (-1:ℝ) 1,
      u < |poly (coefficients w) (m+h) x - poly (coefficients w) m x|} ⊆ shift ⁻¹' U := by
    rintro w ⟨h,hn,x,hx,hlarge⟩
    by_contra! he
    have he' : shift w ∉ H (fun _ => 1) ∪ H a := he
    have bounds (k : ℕ) (hk : k ≤ h) :
        |partialSum (fun j => coefficients w (m+j)) k| ≤ u ∧
        |alternatingPartialSum (fun j => coefficients w (m+j)) k| ≤ u := by
      have h₁ : |epsLinearForm (Finset.range k) (fun _ => 1) (shift w)| < u :=
        lt_of_not_ge fun hh => he' (Or.inl ⟨k,hk.trans hn,hh⟩)
      have h₂ : |epsLinearForm (Finset.range k) a (shift w)| < u :=
        lt_of_not_ge fun hh => he' (Or.inr ⟨k,hk.trans hn,hh⟩)
      simpa [partialSum, alternatingPartialSum, coefficients, ← Nat.add_assoc,
        epsLinearForm, shift, eps, a] using And.intro h₁.le h₂.le
    rw [poly_add_block, add_sub_cancel_left, abs_mul, abs_pow] at hlarge
    apply hlarge.not_ge
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))).trans
      (abs_poly_le_of_two_partial_bounds _ h hx.1 hx.2 (fun k hk => (bounds k hk).1)
        (fun k hk => (bounds k hk).2))
  have hp : mu.real (shift ⁻¹' U) = mu.real U := congrArg ENNReal.toReal
    (law.measure_preimage ((hmeas _).union (hmeas a)).nullMeasurableSet)
  have hsign : ∀ j, a j ^ 2 = 1 := fun j => by
    dsimp [a]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have h₁ := weighted_walk_maximal_tail (fun _ => 1) n hu
  have h₂ := weighted_walk_maximal_tail a n hu
  simp only [hsign, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h₁ h₂
  calc
    _ ≤ mu.real (shift ⁻¹' U) := measureReal_mono sub
    _ = mu.real U := hp
    _ ≤ mu.real (H (fun _ => 1)) + mu.real (H a) := measureReal_union_le ..
    _ ≤ _ := by dsimp [H]; linarith

end Erdos.Problem524
