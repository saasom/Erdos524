module

public import Erdos.Problem524.TwoEndpointTransfer
public import Erdos.Problem524.GaussianProfileTail

/-!
# Erdos/Problem524/EndpointMesh.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Deterministic Lipschitz control on the entire time half-line. Abel summation
reduces the derivative bound to finitely many weighted prefix sums at time zero. -/
theorem profile_oscillation_of_prefix_bounds (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {D s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : ∀ m ≤ n, |partialSum (fun k => a k * (k : ℝ) / n) m| ≤ D * Real.sqrt n) :
    |finiteGaussPoly n (fun i => a (i.val+1)) t -
      finiteGaussPoly n (fun i => a (i.val+1)) s| ≤ D * |t-s| := by
  have hp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let b := fun k : ℕ => a k * (k : ℝ) / n
  let f := finiteGaussPoly n (fun i => a (i.val+1))
  let g := fun u => -finiteGaussPoly n (fun i => b (i.val+1)) u
  have deriv (u : ℝ) : HasDerivAt f (g u) u := by
    dsimp only [f, g, finiteGaussPoly, b]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro i _
    let v := ((i.val:ℝ)+1) / n
    have he := (((hasDerivAt_id u).const_mul (-v)).exp).const_mul (a (i.val+1))
    convert he using 1
    · ext x
      dsimp [v]
      congr 2
      ring
    · dsimp [v]
      push_cast
      ring_nf
  have bound (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : ‖g x‖ ≤ D := by
    dsimp [g]
    rw [abs_neg]
    rw [show (fun i : Fin n => b (i.val+1)) =
      (fun i => b (i.val+1) * (1:ℝ)^(i.val+1)) by simp]
    rw [← poly_endpoint_div_sqrt, one_mul, abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).2 (abs_poly_le_of_partial_bound b n (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hx)
        (Nat.cast_nonneg _))) hD)
  exact (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (deriv x).hasDerivWithinAt) bound hs ht

/-- The Lipschitz constant of either endpoint has a sub-Gaussian tail, uniformly
over the entire time half-line. -/
theorem profile_oscillation_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D) :
    (Measure.pi fun _ : Fin n => ν).real {g | ∃ s ≥ 0, ∃ t ≥ 0,
      D * |t-s| < |finiteGaussPoly n (fun i => sign i.val * g i) t -
        finiteGaussPoly n (fun i => sign i.val * g i) s|} ≤
      (n+1 : ℕ) * (2 * Real.exp (-D^2/2)) := by
  let P := Measure.pi fun _ : Fin n => ν
  let a := fun (g : Fin n → ℝ) k => if hk : k-1 < n then sign (k-1) * g ⟨k-1,hk⟩ else 0
  let E := fun m => {g | D * Real.sqrt n ≤ |partialSum (fun k => a g k * k / n) m|}
  have he (m : ℕ) (hm : m ≤ n) : P.real (E m) ≤ 2 * Real.exp (-D^2/2) := by
    let b := fun i : Fin m => sign i.val * ((i.val:ℝ)+1) / n
    have hN : (0:ℝ) < n := Nat.cast_pos.2 hn
    have hvar : ∑ i : Fin m, (b i)^2 ≤ (n:ℝ) := by
      calc
        _ ≤ ∑ _i : Fin m, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast (i.isLt.trans_le hm)
          have hab : |b i| ≤ 1 := by
            rw [abs_div, abs_mul, hsg, one_mul, abs_of_pos hN, abs_of_nonneg (by positivity)]
            exact (div_le_one hN).2 hi
          exact (sq_le_one_iff_abs_le_one _).2 hab
        _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).2 hm
    have hx := product_linear_abs_tail ν hν (Fin.castLE hm) (Fin.castLE_injective hm)
      b hvar (mul_nonneg hD (Real.sqrt_nonneg (n:ℝ)))
    have hsum (g : Fin n → ℝ) : partialSum (fun k => a g k * k / n) m =
        ∑ i, b i * g (Fin.castLE hm i) := by
      rw [partialSum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [a, b, Nat.add_sub_cancel, i.isLt.trans_le hm, ↓reduceDIte, Nat.cast_add,
        Nat.cast_one]
      change sign i.val * g (Fin.castLE hm i) * ((i.val:ℝ)+1) / n = _
      ring
    dsimp [E]
    simp_rw [hsum]
    apply hx.trans_eq
    rw [mul_pow, Real.sq_sqrt hN.le]
    congr 2
    field_simp
  apply (measureReal_mono (s₂ := ⋃ m ∈ Finset.range (n+1), E m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le ..).trans ?_)
  · rintro g ⟨s,hs,t,ht,hlarge⟩
    by_contra! hb
    simp only [mem_iUnion, not_exists] at hb
    apply hlarge.not_ge
    have h := profile_oscillation_of_prefix_bounds (a g) hn hs ht (D := D) (fun m hm =>
      (lt_of_not_ge (hb m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))).le)
    simpa only [a, Nat.add_sub_cancel, Fin.isLt, ↓reduceDIte] using h
  · apply (Finset.sum_le_sum (fun m hm =>
        he m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)))).trans_eq
    simp

/-- The hard-box Lindeberg estimate on a mesh of normalized, signed endpoint
weights. The row count includes both endpoints. -/
theorem endpoint_mesh_box_comparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (_ : 0 < n) {ι : Type} (J : Finset ι)
      (σ t : ι → ℝ) (_ : ∀ i ∈ J, |σ i| = 1) (_ : ∀ i ∈ J, 0 ≤ t i) {r : ℝ} (_ : 0 < r),
      let A := fun (k : Fin n) i =>
        profileWeight (fun j => (σ i)^(j+1)) n (t i) k.val / r
      let R := Measure.pi (fun _ : Fin n => candidateRademacherLaw)
      let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      let e := C * ((J.card:ℝ)/r)^4 / n
      R.real (linearBox J A 1) ≤ G.real (linearBox J A (1+η)) + e ∧
      G.real (linearBox J A 1) ≤ R.real (linearBox J A (1+η)) + e := by
  obtain ⟨C,hC,h⟩ := linearBoxComparison hη
  refine ⟨C,hC,?_⟩
  intro n hn ι J σ t hσ ht r hr A R G e
  have hA (p : Fin n) (i : ι) (hi : i ∈ J) : |A p i| ≤ r⁻¹ / Real.sqrt n := by
    dsimp [A, profileWeight]
    rw [abs_div, abs_div, abs_mul, abs_pow, hσ i hi, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos hr, abs_of_nonneg (Real.sqrt_nonneg _)]
    have he : Real.exp (-(t i / n) * (p.val+1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (div_nonneg (ht i hi) (Nat.cast_nonneg _))) (by positivity))
    rw [div_right_comm]
    gcongr
    simpa using div_le_div_of_nonneg_right he hr.le
  have budget := mul_le_mul_of_nonneg_left (meshQuarticBudget hn J A hA) hC
  rw [← div_eq_mul_inv, ← mul_div_assoc] at budget
  exact ⟨(h J A).1.trans (add_le_add_right budget _), (h J A).2.trans (add_le_add_right budget _)⟩

end Erdos.Problem524
