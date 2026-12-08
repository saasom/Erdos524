module

public import Erdos.Problem1144.HarperCandidateGaussianLinear
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Erdos/Problem524/FiniteSmallBall.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Finset
open scoped BigOperators

namespace Erdos.Problem524

variable {ι : Type*} [Fintype ι]

/-- Deterministic upper truncation on any nonnegatively weighted quadrature. -/
theorem grid_energy_le (w x : ι → ℝ) {d : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, |x i| ≤ d) :
    ∑ i, w i * x i ^ 2 ≤ (∑ i, w i) * d ^ 2 := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) 2) (hw i)

private theorem normal_laplace {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, Real.exp (-a * x ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 + 2 * a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  simp_rw [mul_assoc, ← Real.exp_add]
  have he (x : ℝ) : -(x ^ 2) / 2 + -a * x ^ 2 = -(a + 1/2) * x ^ 2 := by ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  field_simp
  ring

/-- Exponential Markov for the diagonal Gaussian energy. No eigenvalue has to
be strictly positive, and the event can be any subset of the energy ball. -/
theorem gaussian_energy_laplace (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (A : Set (ι → ℝ)) {s b : ℝ} (hs : 0 ≤ s)
    (hA : ∀ x ∈ A, ∑ i, v i * x i ^ 2 ≤ b) :
    Real.exp (-s * b) * (Measure.pi fun _ : ι => gaussianReal 0 1).real A ≤
      ∏ i, (Real.sqrt (1 + 2 * (s * v i)))⁻¹ := by
  let μ := Measure.pi fun _ : ι => gaussianReal 0 1
  let f := fun x : ι → ℝ => Real.exp (-s * ∑ i, v i * x i ^ 2)
  have hf (x) : f x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sum_nonneg fun i _ =>
      mul_nonneg (hv i) (sq_nonneg _)))
  have hi : Integrable f μ := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop)) 1
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), f] using hf x)
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x => (Real.exp_pos _).le : 0 ≤ᵐ[μ] f) hi (Real.exp (-s * b))
  calc
    _ ≤ Real.exp (-s * b) * μ.real {x | Real.exp (-s * b) ≤ f x} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hA x hx) (neg_nonpos.mpr hs))) (Real.exp_pos _).le
    _ ≤ ∫ x, f x ∂μ := h
    _ = _ := by
      simp only [f, μ, mul_sum, Real.exp_sum]
      rw [integral_fintype_prod_eq_prod (f := fun i x => Real.exp (-s * (v i * x ^ 2)))]
      apply prod_congr rfl
      intro i _
      simpa [neg_mul, mul_assoc] using normal_laplace (mul_nonneg hs (hv i))

end Erdos.Problem524
