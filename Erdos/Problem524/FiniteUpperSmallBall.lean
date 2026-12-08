module

public import Erdos.Problem524.SmallBallGramComparison
public import Erdos.Problem524.LaplaceGram
public import Erdos.Problem524.IndependentModeLower
public import Erdos.Problem524.SmallBallInterface
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Erdos/Problem524/FiniteUpperSmallBall.lean
-/

@[expose] public section

namespace Erdos.Problem524

open MeasureTheory ProbabilityTheory Real Matrix Finset WithLp

/-- Evaluation matrix for the one-indexed profile. -/
noncomputable def finiteGaussGrid {m : ℕ} (n : ℕ) (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ := fun i k =>
  (sqrt n)⁻¹ * exp (-(((k : ℝ) + 1) * t i / n))

/-- Covariance of the profile sampled at the specified times. -/
noncomputable def finiteGaussCov {m : ℕ} (n : ℕ) (t : Fin m → ℝ) :=
  finiteGaussGrid n t * (finiteGaussGrid n t)ᴴ

theorem finiteGaussCov_psd {m : ℕ} (n : ℕ) (t : Fin m → ℝ) :
    (finiteGaussCov n t).PosSemidef := posSemidef_self_mul_conjTranspose _

theorem finiteGaussCov_apply {m n : ℕ} (t : Fin m → ℝ) (i j : Fin m) :
    finiteGaussCov n t i j = (∑ k : Fin n,
      exp ((-(t i + t j) / n) * ((k : ℝ) + 1))) / n := by
  rw [finiteGaussCov, Matrix.mul_apply, Finset.sum_div]
  apply sum_congr rfl
  intro k _
  simp only [conjTranspose_apply, star_trivial, finiteGaussGrid]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), ← exp_add]
  ring_nf

/-- Error against the truncated continuum covariance, before adding the
positive semidefinite tail of the full Cauchy Gram. -/
theorem finiteGaussCov_truncated_error {m n : ℕ} (hn : 0 < n) (t : Fin m → ℝ) (i j : Fin m)
    (hz : 0 < t i + t j) :
    |finiteGaussCov n t i j - (1 - exp (-(t i + t j))) / (t i + t j)| ≤ 1 / (n : ℝ) := by
  let z := t i + t j
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := -z / n
  have hc : c < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) hn'
  let f := fun x : ℝ => exp (c * x)
  have ha : Antitone f := fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonpos_left h hc.le)
  have hu := AntitoneOn.sum_le_integral (a := n) (x₀ := 0) (ha.antitoneOn _)
  have hl := AntitoneOn.integral_le_sum (a := n) (x₀ := 0) (ha.antitoneOn _)
  simp only [zero_add] at hu hl
  have hi : ∫ x in 0..(n : ℝ), f x = ((1 - exp (-z)) / z) * n := by
    have hd (x : ℝ) : HasDerivAt (fun y => exp (c * y) / c) (f x) x := by
      have h1 : HasDerivAt (fun y => exp (c * y) / c) (exp (c * x) * (c * 1) / c) x :=
        ((hasDerivAt_id x).const_mul c).exp.div_const c
      simpa [f, hc.ne] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _)]
    simp [c, hn'.ne', div_eq_mul_inv]
    ring
  have ht := sum_range_succ' (fun k : ℕ => f k) n
  rw [sum_range_succ] at ht
  have hf : f (n : ℝ) = exp (-z) := by simp [f, c, hn'.ne']
  rw [Nat.cast_zero, hf, show f 0 = 1 by simp [f]] at ht
  rw [hi] at hu hl
  rw [finiteGaussCov_apply, Fin.sum_univ_eq_sum_range (fun k : ℕ => f ((k : ℝ) + 1))]
  change |(∑ k ∈ range n, f ((k : ℝ) + 1)) / n - (1 - exp (-z)) / z| ≤ 1 / n
  simp only [Nat.cast_succ] at ht hu
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hn']
    rw [add_mul, neg_mul, one_div_mul_cancel hn'.ne']
    linarith [exp_pos (-z)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
    linarith

/-- The right-endpoint discretization error is bounded by one mesh width.
The second term is the exact continuous tail past the last cell. -/
theorem finiteGaussCov_error {m n : ℕ} (hn : 0 < n) (t : Fin m → ℝ) (i j : Fin m)
    (hz : 0 < t i + t j) :
    |finiteGaussCov n t i j - 1 / (t i + t j)| ≤
      1 / (n : ℝ) + exp (-(t i + t j)) / (t i + t j) := by
  let z := t i + t j
  have h := finiteGaussCov_truncated_error hn t i j hz
  have he : 0 ≤ exp (-z) / z := div_nonneg (exp_pos _).le hz.le
  calc
    _ = |(finiteGaussCov n t i j - (1 - exp (-z)) / z) - exp (-z) / z| := by
      congr 1
      dsimp [z]
      ring
    _ ≤ _ := (abs_sub ..).trans (add_le_add h (abs_of_nonneg he).le)

/-- Grid-energy Chernoff inequality for the actual finite-degree small ball. -/
theorem finiteGaussSmallBall_grid_upper {m n : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    exp (-s * (m * r ^ 2)) * finiteGaussSmallBall n r ≤
      ∏ i, (sqrt (1 + 2 * (s * (finiteGaussCov_psd n t).1.eigenvalues i)))⁻¹ := by
  let A := {y : EuclideanSpace ℝ (Fin m) | ∀ i, |y i| ≤ r}
  have hm : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hle : finiteGaussSmallBall n r ≤ (multivariateGaussian 0 (finiteGaussCov n t)).real A := by
    unfold Measure.real finiteGaussCov
    rw [← (Problem1144.candidate_measurePreserving_pi_gaussian_linear
      (finiteGaussGrid n t)).measure_preimage hm.nullMeasurableSet]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro g hg i
    convert hg (t i) (ht i) using 2
    simp only [finiteGaussPoly, mul_sum, finiteGaussGrid]
    apply sum_congr rfl
    intro k _
    ring
  apply (mul_le_mul_of_nonneg_left hle (exp_pos _).le).trans
  apply spectral_event_upper (finiteGaussCov_psd n t) hm hs
  intro y hy
  simpa [EuclideanSpace.real_norm_sq_eq] using grid_energy_le (fun _ => 1) (fun i => y i)
    (fun _ => zero_le_one) hy

/-- A mesh error small compared with the radius squared can be absorbed by the
identity in the Gaussian transform. This comparison needs no inverse-Gram estimate. -/
theorem finiteGaussSmallBall_mul_pivots {m n : ℕ} (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    {r : ℝ} (hr : 0 < r) {e : ℝ} (he : 0 ≤ e) (hd : m * e ≤ r ^ 2)
    (herr : ∀ i j : Fin m, |finiteGaussCov n (fun k : Fin m => a k) i j -
      1 / (a i + a j)| ≤ e) :
    finiteGaussSmallBall n r * (∏ i : Fin m, |laplaceMode a i (a i)|) ≤
      exp (m / 2) * r ^ m := by
  let S := finiteGaussCov n (fun k : Fin m => a k)
  let C : Matrix (Fin m) (Fin m) ℝ := fun i j => laplaceMode a j (a i)
  let G : Matrix (Fin m) (Fin m) ℝ := fun i j => 1 / (a i + a j)
  have hG : C * Cᴴ = G := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [C, G] using laplace_grid_gram a ha m
  have hS : S.PosSemidef := finiteGaussCov_psd _ _
  have hps := diagonal_shift_sub_psd
    (((hG ▸ (posSemidef_self_mul_conjTranspose C)).1).sub hS.1) he
    (d := r ^ 2) (fun i j => by rw [Matrix.sub_apply]; simpa [G, S, abs_sub_comm] using herr i j)
    (by simpa using hd)
  have hp : (r ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) + S - C * Cᴴ).PosSemidef := by
    rw [hG]
    convert hps using 1
    abel
  let P := ∏ i : Fin m, |laplaceMode a i (a i)|
  have hP : 0 ≤ P := prod_nonneg fun _ _ => abs_nonneg _
  have hP2 : P ^ 2 = G.det := by
    dsimp only [P]
    rw [laplace_grid_det a ha, ← abs_prod, sq_abs]
  by_cases hzero : P = 0
  · change _ * P ≤ _
    rw [hzero, mul_zero]; positivity
  have hC : IsUnit C.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [← hG, det_mul, hz, zero_mul] at hP2
    exact (pow_ne_zero 2 hzero) hP2
  have hh := det_gram_le_of_psd_sub _ _ hC hp
  rw [hG, ← hP2, det_shift_eq_prod hS.1] at hh
  let v := hS.1.eigenvalues
  let s := 1 / (2 * r ^ 2)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have h := finiteGaussSmallBall_grid_upper (n := n) (fun k : Fin m => a k)
    (fun k => (ha k).le) r hs
  change exp (-s * (m * r ^ 2)) * _ ≤ ∏ i, (sqrt (1 + 2 * (s * v i)))⁻¹ at h
  have hroot i : sqrt (1 + 2 * (s * v i)) = sqrt (r ^ 2 + v i) / r := by
    rw [show 1 + 2 * (s * v i) = (r ^ 2 + v i) / r ^ 2 by dsimp [s]; field_simp,
      Real.sqrt_div (by dsimp [v]; positivity [hS.eigenvalues_nonneg i]), Real.sqrt_sq hr.le]
  let D := ∏ i, sqrt (r ^ 2 + v i)
  have hD : 0 < D := prod_pos fun i _ => sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (hS.eigenvalues_nonneg i))
  have hPD : P ≤ D := by
    rw [← Real.sqrt_sq hP]
    apply (Real.sqrt_le_sqrt hh).trans_eq
    exact Real.sqrt_prod _ fun i _ => add_nonneg (sq_nonneg _) (hS.eigenvalues_nonneg i)
  have hsr : -s * (m * r ^ 2) = -(m / 2 : ℝ) := by dsimp [s]; field_simp
  simp only [hsr, hroot, inv_div, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    exp_neg] at h
  change (exp (m / 2))⁻¹ * finiteGaussSmallBall n r ≤ r ^ m / D at h
  have h' := (le_div_iff₀ hD).mp h
  rw [mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (exp_pos _)] at h'
  exact (mul_le_mul_of_nonneg_left hPD ENNReal.toReal_nonneg).trans (h'.trans_eq (mul_comm _ _))

end Erdos.Problem524
