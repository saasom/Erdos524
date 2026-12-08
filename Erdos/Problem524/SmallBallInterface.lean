module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Erdos.Problem524.Basic

/-!
# Erdos/Problem524/SmallBallInterface.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos.Problem524

/-- Finite-degree one-indexed Gaussian Laplace profile
`Y_n(t) = n^{-1/2} ∑_{k=1}^n g_k exp(-k t / n)`.
Matches `profileWeight (fun _ => 1) n t k` in `FiniteLindeberg.lean`. -/
noncomputable def finiteGaussPoly (n : ℕ) (g : Fin n → ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k : Fin n, g k * Real.exp (-(((k.1 : ℝ) + 1) * t / (n : ℝ)))

/-- Small-ball probability for the finite-degree Gaussian Laplace profile on `[0, ∞)`. -/
noncomputable def finiteGaussSmallBall (n : ℕ) (r : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
    {g | ∀ t : ℝ, 0 ≤ t → |finiteGaussPoly n g t| ≤ r}

/-- Shared contract between the finite-degree Gaussian small-ball track (producing
`FiniteGaussSmallBallAsymptotic`) and the probabilistic lower-envelope assembly track
(consuming it to prove the Lebesgue-a.e. sharp logarithmic lower envelope of Erdős #524). -/
structure FiniteGaussSmallBallAsymptotic : Prop where
  upper : ∀ ε : ℝ, 0 < ε → ∃ L₀ C₀ : ℝ, 0 < C₀ ∧
    ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 4 * Real.exp (4 * L) ≤ (n : ℝ) →
      finiteGaussSmallBall n (Real.exp (-L)) ≤
        Real.exp (-((2 / (3 * Real.pi ^ 2)) - ε) * L ^ 3)
  lower : ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ,
    ∀ n : ℕ, 0 < n → ∀ L : ℝ, L₀ ≤ L →
      Real.exp (-((2 / (3 * Real.pi ^ 2)) + ε) * L ^ 3) ≤
        finiteGaussSmallBall n (Real.exp (-L))

end Erdos.Problem524
