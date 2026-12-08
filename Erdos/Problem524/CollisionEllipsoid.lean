module

public import Erdos.Problem524.CubeVolume
public import Erdos.Problem524.SmallBallGramComparison

/-!
# Erdos/Problem524/CollisionEllipsoid.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set WithLp Real Finset
open scoped ENNReal

namespace Erdos.Problem524

variable {k : ℕ} {K : Matrix (Fin k) (Fin k) ℝ}

noncomputable def axis (h : K.PosSemidef) (i : Fin k) :=
  sqrt (1 + h.1.eigenvalues i)

private lemma one_le_axis (h : K.PosSemidef) (i : Fin k) : 1 ≤ axis h i := by
  apply (le_sqrt (by norm_num) (by linarith [h.eigenvalues_nonneg i])).mpr
  linarith [h.eigenvalues_nonneg i]

/-- Inverse semiaxis scaling after the orthogonal change of basis.
The identity shift makes this defined also on zero covariance modes. -/
noncomputable def ellipsoidCoords (h : K.PosSemidef) (x : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k) := toLp 2 fun i =>
  (axis h i)⁻¹ * (h.1.eigenvectorBasis.repr (toLp 2 x)) i

@[fun_prop] theorem continuous_ellipsoidCoords (h : K.PosSemidef) :
    Continuous (ellipsoidCoords h) := by unfold ellipsoidCoords; fun_prop

theorem ellipsoidCoords_sub (h : K.PosSemidef) (x y : Fin k → ℝ) :
    ellipsoidCoords h (x - y) = ellipsoidCoords h x - ellipsoidCoords h y := by
  ext i
  simp [ellipsoidCoords, mul_sub]

theorem norm_ellipsoidCoords_le (h : K.PosSemidef) (x : Fin k → ℝ) :
    ‖ellipsoidCoords h x‖ ≤ ‖toLp 2 x‖ := by
  rw [← h.1.eigenvectorBasis.repr.norm_map (toLp 2 x)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply sum_le_sum
  intro i _
  change ((axis h i)⁻¹ * _) ^ 2 ≤ _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact pow_le_one₀ (by dsimp [axis]; positivity) (inv_le_one_of_one_le₀ (one_le_axis h i))

/-- Lebesgue volume of the enlarged ellipsoid in observation coordinates. -/
theorem volume_ellipsoidCoords (h : K.PosSemidef) :
    volume {x | ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k} ≤
      ENNReal.ofReal ((3 * sqrt (2 * π * exp 1)) ^ k * sqrt (1 + K).det) := by
  let R := fun x : Fin k → ℝ => ofLp (h.1.eigenvectorBasis.repr (toLp 2 x))
  have hR : MeasurePreserving R volume volume := (PiLp.volume_preserving_ofLp _).comp
    (h.1.eigenvectorBasis.measurePreserving_repr.comp (PiLp.volume_preserving_toLp _))
  let D := (diagonal fun i => (axis h i)⁻¹).toLin'
  have hD (x : Fin k → ℝ) (i : Fin k) : D x i = (axis h i)⁻¹ * x i := by
    simp [D, Matrix.toLin'_apply, mulVec, dotProduct, diagonal_apply, ite_mul]
  let S := {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ 9 * (k : ℝ)}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he : {x | ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k} = R ⁻¹' (D ⁻¹' S) := by
    ext x
    change ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k ↔ ∑ i, (D (R x) i) ^ 2 ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3 * sqrt k),
      EuclideanSpace.real_norm_sq_eq, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    simp only [hD]
    norm_num [ellipsoidCoords, R, S]
  have hdet : LinearMap.det D = (∏ i, axis h i)⁻¹ := by
    rw [LinearMap.det_toLin', det_diagonal, prod_inv_distrib]
  have hp : 0 < ∏ i, axis h i := prod_pos fun i _ => zero_lt_one.trans_le (one_le_axis h i)
  have hroot : sqrt (1 + K).det = ∏ i, axis h i := by
    rw [← one_smul ℝ (1 : Matrix (Fin k) (Fin k) ℝ), det_shift_eq_prod h.1, sqrt_prod]
    · rfl
    · intro i _
      linarith [h.eigenvalues_nonneg i]
  rw [he, hR.measure_preimage ((D.continuous_of_finiteDimensional.measurable hS).nullMeasurableSet),
    Measure.addHaar_preimage_linearMap volume (hdet ▸ inv_ne_zero hp.ne') S, hdet,
    inv_inv, abs_of_pos hp, hroot, mul_comm _ (∏ i, axis h i), ENNReal.ofReal_mul hp.le]
  exact mul_le_mul_right (volume_quadratic_ball k) _

private lemma gaussian_energy_quarter (k : ℕ) :
    3 / 4 ≤ (Measure.pi fun _ : Fin k => gaussianReal 0 1).real
      {x | ∑ i, x i ^ 2 ≤ 4 * (k : ℝ)} := by
  cases k with
  | zero => norm_num [Set.ofPred_true]
  | succ k =>
    let μ := Measure.pi fun _ : Fin (k + 1) => gaussianReal 0 1
    let Q := fun x : Fin (k + 1) → ℝ => ∑ i, x i ^ 2
    have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      IsGaussian.memLp_two_id.integrable_sq
    have hμ (i : Fin (k + 1)) : Integrable (fun x : Fin (k + 1) → ℝ => x i ^ 2) μ :=
      integrable_comp_eval (μ := fun _ => gaussianReal 0 1) (f := fun x : ℝ => x ^ 2) hsq
    have h1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using (variance_eq_integral (μ := gaussianReal 0 1) (X := id)
        measurable_id.aemeasurable).symm
    have hE : ∫ x, Q x ∂μ = k + 1 := by
      rw [show (∫ x, Q x ∂μ) = _ from integral_finsetSum _ fun i _ => hμ i]
      simp [μ, integral_comp_eval (μ := fun _ : Fin (k + 1) => gaussianReal 0 1)
        (f := fun x : ℝ => x ^ 2) hsq.1, h1]
    let b := 4 * ((k : ℝ) + 1)
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := Q)
      (ae_of_all _ fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (integrable_finsetSum _ fun i _ => hμ i) b
    rw [hE] at hm
    have ht : μ.real {x | b ≤ Q x} ≤ 1 / 4 := by
      apply le_of_mul_le_mul_left (a := b) _ (by dsimp [b]; positivity)
      exact hm.trans_eq (by dsimp [b]; ring)
    have hc := measureReal_mono (μ := μ) (show {x | b ≤ Q x}ᶜ ⊆ {x | Q x ≤ b} from
      fun x hx => (lt_of_not_ge (show ¬ b ≤ Q x from hx)).le)
    rw [measureReal_compl (measurableSet_le measurable_const (by dsimp [Q]; fun_prop)),
      probReal_univ] at hc
    push_cast
    change 3 / 4 ≤ μ.real {x | Q x ≤ b}
    linarith

/-- A linear image of standard Gaussian coefficients lands in the typical
ellipsoid with probability at least three quarters, including singular Grams. -/
theorem gaussian_ellipsoid_mass {n : ℕ} (Z : Matrix (Fin k) (Fin n) ℝ) :
    3 / 4 ≤ (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      {g | ‖ellipsoidCoords (posSemidef_self_mul_conjTranspose Z) (Z *ᵥ g)‖ ≤ 2 * sqrt k} := by
  let h := posSemidef_self_mul_conjTranspose Z
  let E := {x : EuclideanSpace ℝ (Fin k) | ‖ellipsoidCoords h (ofLp x)‖ ≤ 2 * sqrt k}
  have hm : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have he := (Problem1144.candidate_measurePreserving_pi_gaussian_linear Z).measure_preimage
    hm.nullMeasurableSet
  have hs := (spectralSample_preserving h).measure_preimage hm.nullMeasurableSet
  apply (gaussian_energy_quarter k).trans
  unfold Measure.real
  apply le_trans _ (congrArg ENNReal.toReal (hs.trans he.symm)).le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  change ‖ellipsoidCoords h (ofLp (spectralSample h x))‖ ≤ 2 * sqrt k
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
  apply (sum_le_sum fun i _ => ?_).trans (show ∑ i, x i ^ 2 ≤ 2 ^ 2 * (k : ℝ) by
    norm_num; exact hx)
  simp only [ellipsoidCoords, spectralSample, toLp_ofLp, LinearIsometryEquiv.apply_symm_apply]
  change ((axis h i)⁻¹ * (sqrt (h.1.eigenvalues i) * x i)) ^ 2 ≤ x i ^ 2
  rw [← mul_assoc, ← div_eq_inv_mul, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  apply pow_le_one₀ (by dsimp [axis]; positivity)
  apply (div_le_one (zero_lt_one.trans_le (one_le_axis h i))).mpr
  exact sqrt_le_sqrt (by linarith)

end Erdos.Problem524
