module

public import Erdos.Problem524.CubeCollision

/-!
# Erdos/Problem524/GaussianRowBudget.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set Finset
open scoped ENNReal

namespace Erdos.Problem524

/-- The expected absolute value of a Gaussian row is at most its Euclidean
length. No nondegeneracy is needed. -/
theorem gaussian_row_abs_integral {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun g => |a ⬝ᵥ g|) (gaussianCoeffs n) ∧
    ∫ g, |a ⬝ᵥ g| ∂gaussianCoeffs n ≤ sqrt (∑ i, a i ^ 2) := by
  let A : Matrix (Fin 1) (Fin n) ℝ := fun _ => a
  let v := ∑ i, a i ^ 2
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have hp : MeasurePreserving (fun g => a ⬝ᵥ g) (gaussianCoeffs n)
      (gaussianReal 0 v.toNNReal) := by
    have h := (measurePreserving_eval_multivariateGaussian
      (i := (0 : Fin 1)) (posSemidef_self_mul_conjTranspose A)).comp
      (Problem1144.candidate_measurePreserving_pi_gaussian_linear A)
    simp only [mul_apply, conjTranspose_apply, star_trivial] at h
    simpa [A, sq, v, Function.comp_def, dotProduct] using h
  let ν := gaussianReal 0 v.toNNReal
  have hi : MemLp (fun x : ℝ => |x|) 2 ν := IsGaussian.memLp_two_id.norm
  refine ⟨hp.integrable_comp_of_integrable (hi.integrable (by norm_num)), ?_⟩
  change ∫ g, (abs ∘ fun g => a ⬝ᵥ g) g ∂_ ≤ _
  rw [hp.hasLaw.integral_comp (by fun_prop)]
  have hs : ∫ x, x ^ 2 ∂ν = v := by
    simpa [ν, Real.coe_toNNReal _ hv] using
      (variance_eq_integral (μ := ν) (X := id) measurable_id.aemeasurable).symm
  have h := variance_nonneg (fun x : ℝ => |x|) ν
  rw [variance_eq_sub hi] at h
  simp only [Pi.pow_apply, sq_abs, hs, sub_nonneg] at h
  exact le_sqrt_of_sq_le h

/-- Tonelli and the first absolute moment bound for a countable family of
Gaussian linear forms on the same coefficient vector. -/
theorem gaussian_row_series_mean {n : ℕ} {ι : Type*} [Countable ι]
    (a : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∫⁻ g, ∑' i, ENNReal.ofReal (w i * |a i ⬝ᵥ g|) ∂gaussianCoeffs n) ≤
      ∑' i, ENNReal.ofReal (w i * sqrt (∑ k, a i k ^ 2)) := by
  rw [lintegral_tsum (fun _ => by apply Measurable.aemeasurable; dsimp [dotProduct]; fun_prop)]
  apply ENNReal.tsum_le_tsum
  intro i
  have hi := gaussian_row_abs_integral (a i)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.const_mul _) (ae_of_all _ fun g =>
    mul_nonneg (hw i) (abs_nonneg _)), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi.2 (hw i))

/-- Markov on the complement of a measurable good event. The envelope can
be an uncountable supremum since only its lower integral is needed. -/
theorem good_mass_of_mean {n : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (F : (Fin n → ℝ) → ℝ≥0∞) {H E : ℝ} (hH : 0 < H) (hE : 0 ≤ E)
    (hbad : ∀ g ∉ A, ENNReal.ofReal H ≤ F g)
    (hm : ∫⁻ g, F g ∂gaussianCoeffs n ≤ ENNReal.ofReal E) :
    1 - E / H ≤ (gaussianCoeffs n).real A := by
  let μ := gaussianCoeffs n
  have h : ENNReal.ofReal H * μ Aᶜ ≤ ENNReal.ofReal E := by
    calc
      _ = ∫⁻ g, (Aᶜ.indicator fun _ => ENNReal.ofReal H) g ∂μ := by
        rw [lintegral_indicator hA.compl, setLIntegral_const]
      _ ≤ ∫⁻ g, F g ∂μ := lintegral_mono (fun g => by
        by_cases hg : g ∈ A
        · simp [hg]
        · simpa [hg] using hbad g hg)
      _ ≤ _ := hm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hH.le, ENNReal.toReal_ofReal hE] at hreal
  change H * μ.real Aᶜ ≤ E at hreal
  rw [measureReal_compl hA, probReal_univ, mul_comm, ← le_div_iff₀ hH] at hreal
  change _ ≤ μ.real A
  linarith

theorem series_remainder_enorm {a : ℕ → ℝ} {v : ℝ} (hs : HasSum a v) (d : ℕ) :
    ‖v - ∑ m ∈ range d, a m‖ₑ ≤ ∑' m, ‖a (m + d)‖ₑ := by
  rw [← ((hasSum_nat_add_iff' d).mpr hs).tsum_eq]
  exact enorm_tsum_le_tsum_enorm

end Erdos.Problem524
