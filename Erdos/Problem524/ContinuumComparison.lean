module

public import Erdos.Problem524.EndpointMesh

/-!
# Erdos/Problem524/ContinuumComparison.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Both endpoint profiles use the same input vector. -/
def jointEndpointBox (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0, |finiteGaussPoly n (fun i => σ^(i.val+1)*g i) t| ≤ r}

private def meshBox {M : ℕ} (t : Fin M → ℝ) (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ σ : ℝ, |σ| = 1 → ∀ j, |finiteGaussPoly n (fun i => σ^(i.val+1)*g i) (t j)| ≤ r}

private theorem mesh_recovery (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) {n M : ℕ} (hn : 0 < n) (times : Fin M → ℝ)
    {T d D b : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hb : 0 < b) (hd : 0 ≤ d)
    (ht : ∀ j, 0 ≤ times j) (cover : ∀ t ∈ Icc 0 T, ∃ j, |t - times j| ≤ d) :
    let P := Measure.pi fun _ : Fin n => ν
    P.real (meshBox times n b) ≤ P.real (jointEndpointBox n (b+D*d)) +
      2*(n+1)*(2*Real.exp (-D^2/2) + 2*Real.exp (-b^2*T)) := by
  let P := Measure.pi fun _ : Fin n => ν
  let Y := fun (g : Fin n → ℝ) (σ : ℝ) => finiteGaussPoly n (fun i => σ^(i.val+1)*g i)
  let A := fun σ => {g | ∃ s ≥ 0, ∃ t ≥ 0, D * |t-s| < |Y g σ t - Y g σ s|}
  let Z := fun σ => {g | ∃ t ≥ T, b < |Y g σ t|}
  let E := fun σ => A σ ∪ Z σ
  have hbnd (σ : ℝ) (hσ : |σ| = 1) : P.real (E σ) ≤
      (n+1)*(2*Real.exp (-D^2/2) + 2*Real.exp (-b^2*T)) := by
    have hsg (k : ℕ) : |σ^(k+1)| = 1 := by rw [abs_pow, hσ, one_pow]
    have H := profile_oscillation_tail ν hν _ hsg hn hD
    have K := product_profile_tail_truncation ν hν _ hsg hn hT hb
    apply (measureReal_union_le ..).trans
    push_cast at H K
    exact (add_le_add H K).trans_eq (mul_add ..).symm
  have sub : meshBox times n b ⊆ jointEndpointBox n (b+D*d) ∪ (E 1 ∪ E (-1)) := by
    intro g hg
    apply or_iff_not_imp_right.2
    intro hgood σ hσ t ht0
    have he : g ∉ E σ := by
      rcases abs_choice σ with h | h
      · rw [hσ] at h
        rw [← h]
        exact fun z => hgood (Or.inl z)
      · rw [hσ] at h
        rw [show σ = -1 by linarith]
        exact fun z => hgood (Or.inr z)
    change |Y g σ t| ≤ _
    by_cases h : t ≤ T
    · obtain ⟨j,hj⟩ := cover t ⟨ht0,h⟩
      have hdiff : |Y g σ t - Y g σ (times j)| ≤ D*|t - times j| :=
        le_of_not_gt fun hh => he (Or.inl ⟨times j,ht j,t,ht0,hh⟩)
      have hmesh : |Y g σ (times j)| ≤ b := hg σ hσ j
      linarith [(abs_sub_abs_le_abs_sub _ _).trans hdiff, mul_le_mul_of_nonneg_left hj hD]
    · have hh : |Y g σ t| ≤ b := le_of_not_gt fun hh => he (Or.inr ⟨t,(le_of_not_ge h),hh⟩)
      linarith [mul_nonneg hD hd]
  have h := (measureReal_mono (μ := P) sub).trans (measureReal_union_le ..)
  linarith [measureReal_union_le (μ := P) (E 1) (E (-1)), hbnd 1 (by norm_num),
    hbnd (-1) (by norm_num)]

private theorem sign_subGaussian : HasSubgaussianMGF id 1 candidateRademacherLaw := by
  let q := fun i : Fin 1 => i.val
  have H := (measurePreserving_eval (fun _ : Fin 1 => candidateRademacherLaw) 0).comp
    (signBlockLaw q Fin.val_injective)
  rw [← H.map_eq]
  exact (HasSubgaussianMGF.id_map_iff H.measurable.aemeasurable).2 (hasSubgaussianMGF_eps 0)

private def side (v : Bool) : ℝ := if v then 1 else -1

private theorem abs_side (v : Bool) : |side v| = 1 := by cases v <;> norm_num [side]

private theorem meshBox_eq {M n : ℕ} (times : Fin M → ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    linearBox Finset.univ (fun (k : Fin n) (j : Fin M × Bool) =>
      profileWeight (fun i => (side j.2)^(i+1)) n (times j.1) k.val / r) z =
      meshBox times n (z*r) := by
  have row (g : Fin n → ℝ) (σ t : ℝ) :
      (∑ k : Fin n, profileWeight (fun i => σ^(i+1)) n t k.val / r * g k) =
        finiteGaussPoly n (fun i => σ^(i.val+1)*g i) t / r := by
    rw [finiteGaussPoly, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [profileWeight]
    ring_nf
  ext g
  simp only [linearBox, mem_setOf_eq, Finset.mem_univ, forall_const, row, abs_div,
    abs_of_pos hr, div_le_iff₀ hr]
  constructor
  · intro h σ hσ j
    rcases abs_choice σ with h' | h'
    · rw [hσ] at h'
      simpa only [side, if_true, ← h'] using h (j,true)
    · rw [hσ] at h'
      have e : σ = -1 := by linarith
      simpa only [side, Bool.false_eq_true, if_false, e] using h (j,false)
  · exact fun h j => h _ (abs_side _) _

/-- Lindeberg comparison of the continuum events in both directions.
The mesh is regular with spacing d and contains floor(T/d)+1 time points. -/
theorem continuum_endpoint_comparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {T d D r : ℝ},
      0 < T → 0 < d → 0 ≤ D → 0 < r →
      let M := ⌊T/d⌋₊ + 1
      let b := (1+η)*r
      let e := C * ((2*M:ℝ)/r)^4 / n +
        2*(n+1)*(2*Real.exp (-D^2/2) + 2*Real.exp (-b^2*T))
      let R := Measure.pi fun _ : Fin n => candidateRademacherLaw
      let G := Measure.pi fun _ : Fin n => gaussianReal 0 1
      R.real (jointEndpointBox n r) ≤ G.real (jointEndpointBox n (b+D*d)) + e ∧
      G.real (jointEndpointBox n r) ≤ R.real (jointEndpointBox n (b+D*d)) + e := by
  obtain ⟨C,hC,h⟩ := endpoint_mesh_box_comparison hη
  refine ⟨C,hC,?_⟩
  intro n hn T d D r hT hd hD hr M b e R G
  let times := fun i : Fin M => (i.val:ℝ)*d
  have hp (j : Fin M) : 0 ≤ times j := mul_nonneg (Nat.cast_nonneg _) hd.le
  have cover (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ j, |t - times j| ≤ d := by
    let j : Fin M := ⟨⌊t/d⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right ht.2 hd.le))⟩
    refine ⟨j,?_⟩
    have h₁ := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg ht.1 hd.le))
    have h₂ := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (t/d))
    change |t - (⌊t/d⌋₊:ℝ)*d| ≤ d
    rw [abs_of_nonneg (sub_nonneg.2 h₁)]
    linarith
  have hs := h hn (Finset.univ : Finset (Fin M × Bool)) (fun p => side p.2)
    (fun p => times p.1) (fun p _ => abs_side p.2) (fun p _ => hp p.1) hr
  dsimp only at hs
  simp only [meshBox_eq times hr, one_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hs
  have sub : jointEndpointBox n r ⊆ meshBox times n r := fun g hg σ hσ j => hg σ hσ _ (hp j)
  have hb : 0 < b := mul_pos (by linarith) hr
  have hR := mesh_recovery _ sign_subGaussian hn times hT hD hb hd.le hp cover
  have hG := mesh_recovery (gaussianReal 0 1)
    (candidate_hasSubgaussianMGF_of_gaussianReal Measure.map_id le_rfl) hn times hT hD hb hd.le
    hp cover
  dsimp [R,G,e,b] at *
  rw [mul_comm (M:ℝ) 2] at hs
  constructor <;> linarith [measureReal_mono (μ := R) sub, measureReal_mono (μ := G) sub,
    hs.1, hs.2]

end Erdos.Problem524
