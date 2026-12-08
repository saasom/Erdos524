module

public import Erdos.Problem1144.HarperCandidateGaussianLinear
public import Erdos.Problem524.GaussianProfileTail

/-!
# Erdos/Problem524/GaussianEndpointPairing.lean
-/

@[expose] public section

open scoped NNReal
open MeasureTheory ProbabilityTheory Set WithLp Matrix Erdos.Problem1144

namespace Erdos.Problem524

private noncomputable def rotationRow {m : ℕ} :
    Matrix (Fin m ⊕ Fin m) (Fin m × Fin 2) ℝ :=
  Sum.elim (fun j p => if p.1 = j then (Real.sqrt 2)⁻¹ else 0)
    (fun j p => if p.1 = j then (if p.2 = 0 then -1 else 1) / Real.sqrt 2 else 0)

private theorem rotationRow_gram (m : ℕ) :
    (rotationRow (m := m)) * (rotationRow (m := m))ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hs₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  cases i with
  | inl i | inr i =>
    cases j with
    | inl j | inr j =>
      by_cases h : i = j
      · subst j
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul, mul_ite]
        field_simp; nlinarith
      · simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul, mul_ite, h,
          Ne.symm h]

/-- Simultaneously rotate all adjacent pairs. The two resulting coefficient
vectors have the product of the two standard Gaussian product laws. -/
theorem measurePreserving_gaussianPairs (m : ℕ) :
    MeasurePreserving (fun g : Fin (m * 2) → ℝ =>
      ((fun j : Fin m => (g (finProdFinEquiv (j, (0 : Fin 2))) +
        g (finProdFinEquiv (j, (1 : Fin 2)))) / Real.sqrt 2),
       (fun j : Fin m => (g (finProdFinEquiv (j, (1 : Fin 2))) -
        g (finProdFinEquiv (j, (0 : Fin 2)))) / Real.sqrt 2)))
      (Measure.pi fun _ => gaussianReal 0 1)
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  let I := Fin m ⊕ Fin m
  have hrot := candidate_measurePreserving_pi_gaussian_linear (rotationRow (m := m))
  rw [rotationRow_gram, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian] at hrot
  have hback : MeasurePreserving (ofLp : EuclideanSpace ℝ I → (I → ℝ))
      ((Measure.pi fun _ => gaussianReal 0 1).map (toLp 2))
      (Measure.pi fun _ => gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hreindex := measurePreserving_piCongrLeft (fun _ : Fin m × Fin 2 => gaussianReal 0 1)
    finProdFinEquiv.symm
  have idx (g : Fin (m * 2) → ℝ) (p : Fin m × Fin 2) :
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv.symm g p =
        g (finProdFinEquiv p) := by
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) finProdFinEquiv.symm
      g (finProdFinEquiv p)
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : I => gaussianReal 0 1)).comp
    (hback.comp (hrot.comp hreindex))
  convert h using 1
  funext g
  apply Prod.ext <;> funext j
  · change _ = ∑ p, rotationRow (.inl j) p *
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv.symm g p
    simp_rw [idx]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul, Finset.sum_add_distrib]
    ring
  · change _ = ∑ p, rotationRow (.inr j) p *
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv.symm g p
    simp_rw [idx]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul]
    ring

/-- The mismatch between odd-degree weights and the next even-degree weights
telescopes. The error bound is uniform all the way down to x = 0. -/
theorem adjacent_weight_error (a : ℕ → ℝ) (m : ℕ) {x B : ℝ}
    (hx : x ∈ Icc 0 1) (hB : 0 ≤ B) (ha : ∀ j < m, |a j| ≤ B) :
    |∑ j ∈ Finset.range m, a j * (x^(2*j+1) - x^(2*j+2))| ≤ B := by
  have dec (k : ℕ) : x^(k+1) ≤ x^k :=
    by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2
  have bound (k : ℕ) (hk : k ≤ m) :
      |∑ j ∈ Finset.range k, a j * (x^(2*j+1) - x^(2*j+2))| ≤ B*(1-x^(2*k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (dec (2*k+1)))]
      have ht := mul_le_mul_of_nonneg_right (ha k (by omega))
        (sub_nonneg.mpr (dec (2*k+1)))
      have hgap := mul_le_mul_of_nonneg_left (dec (2*k)) hB
      rw [show 2*(k+1) = 2*k+2 by omega]
      linarith [ih (by omega)]
  exact (bound m le_rfl).trans (mul_le_of_le_one_right hB
    (sub_le_self _ (pow_nonneg hx.1 _)))

/-- A simultaneous small-ball test on the rotated profiles has exactly the square
of the single-endpoint probability appearing in the analytic interface. -/
theorem gaussianPairs_smallBall (m : ℕ) (r : ℝ) :
    (Measure.pi fun _ : Fin (m*2) => gaussianReal 0 1).real {g |
      (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j,(0:Fin 2))) + g (finProdFinEquiv (j,(1:Fin 2)))) /
          Real.sqrt 2) t| ≤ r) ∧
      (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j,(1:Fin 2))) - g (finProdFinEquiv (j,(0:Fin 2)))) /
          Real.sqrt 2) t| ≤ r)} = finiteGaussSmallBall m r ^ 2 := by
  let A : Set (Fin m → ℝ) := {g | ∀ t ≥ 0, |finiteGaussPoly m g t| ≤ r}
  have hm : MeasurableSet A := by
    apply IsClosed.measurableSet
    simp only [A, ofPred_forall]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    unfold finiteGaussPoly
    exact isClosed_le (by fun_prop) continuous_const
  have hp := (measurePreserving_gaussianPairs m).measure_preimage (hm.prod hm).nullMeasurableSet
  rw [Measure.prod_prod] at hp
  have hpre : ((fun g : Fin (m * 2) → ℝ =>
      ((fun j : Fin m => (g (finProdFinEquiv (j, (0 : Fin 2))) +
        g (finProdFinEquiv (j, (1 : Fin 2)))) / Real.sqrt 2),
       (fun j : Fin m => (g (finProdFinEquiv (j, (1 : Fin 2))) -
        g (finProdFinEquiv (j, (0 : Fin 2)))) / Real.sqrt 2))) ⁻¹' (A ×ˢ A)) =
      {g | (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j, (0 : Fin 2))) + g (finProdFinEquiv (j, (1 : Fin 2)))) /
          Real.sqrt 2) t| ≤ r) ∧
      (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j, (1 : Fin 2))) - g (finProdFinEquiv (j, (0 : Fin 2)))) /
          Real.sqrt 2) t| ≤ r)} := by
    ext g; simp [A]
  rw [hpre] at hp
  simpa only [A, Measure.real, finiteGaussSmallBall, ENNReal.toReal_mul, pow_two] using
    congrArg ENNReal.toReal hp

/-- Uniform, even-degree coupling bound before dividing both sums by √(2m).
The odd coefficient carries sign σ, and the even coefficient always has sign +. -/
theorem paired_polynomial_error (m : ℕ) (g : Fin (m * 2) → ℝ) {σ x B : ℝ}
    (hσ : |σ| = 1) (hx : x ∈ Icc 0 1) (hB : 0 ≤ B)
    (hg : ∀ j : Fin m, |g (finProdFinEquiv (j,(0:Fin 2)))| ≤ B) :
    |(∑ j : Fin m, (σ*g (finProdFinEquiv (j,(0:Fin 2))) * x^(2*j.val+1) +
          g (finProdFinEquiv (j,(1:Fin 2))) * x^(2*j.val+2))) -
      ∑ j : Fin m, (σ*g (finProdFinEquiv (j,(0:Fin 2))) +
          g (finProdFinEquiv (j,(1:Fin 2)))) * (x^2)^(j.val+1)| ≤ B := by
  let a := fun j => if h : j < m then σ*g (finProdFinEquiv (⟨j,h⟩,(0:Fin 2))) else 0
  have bound := adjacent_weight_error a m hx hB (fun j hj => by
    simpa [a, hj, abs_mul, hσ] using hg ⟨j,hj⟩)
  rw [← Fin.sum_univ_eq_sum_range] at bound
  rw [← Finset.sum_sub_distrib]
  convert bound using 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [a, j.isLt, ↓reduceDIte, Fin.eta, ← pow_mul, Nat.mul_add, Nat.mul_one]
  ring

private theorem finiteGaussPoly_eq_powers (n : ℕ) (v : Fin n → ℝ) (t : ℝ) :
    finiteGaussPoly n v t = (∑ i, v i * Real.exp (-t/n)^(i.val+1)) / Real.sqrt n := by
  rw [finiteGaussPoly, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

private def pairCoord {m : ℕ} (g : Fin (m * 2) → ℝ) (j : Fin m) (i : Fin 2) : ℝ :=
  g (finProdFinEquiv (j,i))

private noncomputable def rotated {m : ℕ} (σ : ℝ) (g : Fin (m * 2) → ℝ) : Fin m → ℝ :=
  fun j => (σ * pairCoord g j 0 + pairCoord g j 1) / Real.sqrt 2

/-- Pathwise error for the actual two finite-degree Gaussian endpoint profiles.
The same bound holds simultaneously at every nonnegative time. -/
theorem gaussian_endpoint_pair_error {m : ℕ} (g : Fin (m * 2) → ℝ) {σ t B : ℝ}
    (hσ : |σ| = 1) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hg : ∀ j : Fin m, |g (finProdFinEquiv (j,(0:Fin 2)))| ≤ B) :
    |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t -
      finiteGaussPoly m (fun j => (σ * g (finProdFinEquiv (j,(0:Fin 2))) +
        g (finProdFinEquiv (j,(1:Fin 2)))) / Real.sqrt 2) t| ≤ B / Real.sqrt (m*2) := by
  let x := Real.exp (-t/(m*2:ℝ))
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (by positivity))⟩
  have hx2 : Real.exp (-t/m) = x^2 := by
    dsimp [x]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : σ^2 = 1 := by rw [← sq_abs, hσ]; norm_num
  have odd (j : ℕ) : σ^(2*j+1) = σ := by simp [pow_succ, pow_mul, hs]
  have even (j : ℕ) : σ^(2*j+2) = 1 := by rw [pow_add, pow_mul, hs]; simp
  have lhs : finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t =
      (∑ j : Fin m, (σ*pairCoord g j 0 * x^(2*j.val+1) +
        pairCoord g j 1 * x^(2*j.val+2))) / Real.sqrt (m*2) := by
    rw [finiteGaussPoly_eq_powers, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two]
    simp only [finProdFinEquiv_apply_val, Fin.val_zero, zero_add, Fin.val_one,
      show 1+2*j.val+1 = 2*j.val+2 by omega, odd, even, one_mul, pairCoord, x]
  have rhs : finiteGaussPoly m (rotated σ g) t =
      (∑ j : Fin m, (σ*pairCoord g j 0 + pairCoord g j 1)*(x^2)^(j.val+1)) /
        Real.sqrt (m*2) := by
    rw [finiteGaussPoly_eq_powers, hx2, Real.sqrt_mul (Nat.cast_nonneg m)]
    simp_rw [rotated, div_mul_eq_mul_div, ← Finset.sum_div]
    ring
  change |finiteGaussPoly (m*2) _ t - finiteGaussPoly m (rotated σ g) t| ≤ _
  rw [lhs, rhs, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (paired_polynomial_error m g hσ hx hB hg) (Real.sqrt_nonneg _)

/-- Small-ball probabilities for the shared Gaussian endpoints can be compared
on the whole half-line to the square from the interface. -/
theorem gaussian_two_endpoint_comparison (m : ℕ) (r : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    let P := (Measure.pi fun _ : Fin (m*2) => gaussianReal 0 1).real
      {g | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0,
        |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t| ≤ r}
    let d := B / Real.sqrt (m*2)
    let e := 2*m*Real.exp (-B^2/2)
    finiteGaussSmallBall m (r-d)^2 - e ≤ P ∧ P ≤ finiteGaussSmallBall m (r+d)^2 + e := by
  let G := Measure.pi fun _ : Fin (m*2) => gaussianReal 0 1
  let bad := {g : Fin (m * 2) → ℝ | ∃ j : Fin m, B ≤ |pairCoord g j 0|}
  have he : G.real bad ≤ 2*m*Real.exp (-B^2/2) := by
    simpa [G,bad,pairCoord] using candidate_gaussian_maximum_tail_le
      (X := fun (j : Fin m) (g : Fin (m * 2) → ℝ) => g (finProdFinEquiv (j,(0:Fin 2))))
      (fun j => (measurePreserving_eval (fun _ : Fin (m*2) => gaussianReal 0 1) _).map_eq)
      (fun _ => (le_rfl : (1:ℝ≥0) ≤ 1)) hB
  let full := fun b => {g : Fin (m * 2) → ℝ | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0,
    |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t| ≤ b}
  let pair := fun b => {g : Fin (m * 2) → ℝ | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0,
    |finiteGaussPoly m (rotated σ g) t| ≤ b}
  have hp (b : ℝ) : G.real (pair b) = finiteGaussSmallBall m b ^ 2 := by
    rw [← gaussianPairs_smallBall]
    congr 1
    ext g
    have pos : rotated 1 g = fun j => (pairCoord g j 0 + pairCoord g j 1) / Real.sqrt 2 := by
      funext j
      simp [rotated]
    have neg : rotated (-1) g = fun j => (pairCoord g j 1 - pairCoord g j 0) / Real.sqrt 2 := by
      funext j
      simp [rotated, sub_eq_neg_add]
    change (∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0, |finiteGaussPoly m (rotated σ g) t| ≤ b) ↔ _
    constructor
    · intro hw
      exact ⟨pos ▸ hw 1 (by norm_num), neg ▸ hw (-1) (by norm_num)⟩
    · rintro ⟨hl,hr⟩ σ hσ
      rcases abs_choice σ with h | h
      · rw [hσ] at h
        rw [← h, pos]
        exact hl
      · rw [hσ] at h
        rw [show σ = -1 by linarith, neg]
        exact hr
  let d := B / Real.sqrt (m*2)
  have compare (g : Fin (m * 2) → ℝ) (hg : g ∉ bad) (σ : ℝ) (hs : |σ| = 1)
      (t : ℝ) (ht : 0 ≤ t) :
      |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t -
        finiteGaussPoly m (rotated σ g) t| ≤ d := gaussian_endpoint_pair_error g hs ht hB
        (fun j => (lt_of_not_ge fun h => hg ⟨j,h⟩).le)
  have hin : pair (r-d) ⊆ full r ∪ bad := by
    intro g hg
    apply or_iff_not_imp_right.2
    intro hb σ hs t ht
    have hh := (abs_sub_abs_le_abs_sub _ _).trans (compare g hb σ hs t ht)
    linarith [hg σ hs t ht]
  have hout : full r ⊆ pair (r+d) ∪ bad := by
    intro g hg
    apply or_iff_not_imp_right.2
    intro hb σ hs t ht
    have h := compare g hb σ hs t ht
    rw [abs_sub_comm] at h
    have hh := (abs_sub_abs_le_abs_sub _ _).trans h
    linarith [hg σ hs t ht]
  have H := (measureReal_mono (μ := G) hin).trans (measureReal_union_le ..)
  have K := (measureReal_mono (μ := G) hout).trans (measureReal_union_le ..)
  rw [hp] at H K
  change _ - _ ≤ G.real (full r) ∧ G.real (full r) ≤ _
  constructor <;> linarith

end Erdos.Problem524
