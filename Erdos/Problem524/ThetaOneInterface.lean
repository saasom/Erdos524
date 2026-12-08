module

public import Erdos.Problem524.SmallBallInterface
public import Erdos.Problem524.ThetaOneAudit

/-!
# Erdos/Problem524/ThetaOneInterface.lean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace Erdos.Problem524

/-- The Cauchy covariance matrix `K_{ij} = 1 / (e^{t_i} + e^{t_j})` on a finite
node configuration `t : Fin m → ℝ`. -/
noncomputable def cauchyMatrix {m : ℕ} (t : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => 1 / (Real.exp (t i) + Real.exp (t j))

/-- Uniform discrete Cauchy determinant upper bound over all finite configurations
`t : Fin m → ℝ` in `[0, ∞)`, including repeated points (where `det = 0`).
Shared between Wave 3 Sprint 1 (proving it) and Wave 3 Sprint 2 (consuming it
for every principal minor of `I + e^u K`). -/
def CauchyDetUpper : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 2 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (m : ℕ) (t : Fin m → ℝ), (∀ i, 0 ≤ t i) →
      Matrix.det (Real.exp u • cauchyMatrix t) ≤
        Real.exp ((u + Real.log u) ^ 3 / (6 * Real.pi ^ 2) + C * u ^ 2)

/-- Shared contract for the Wave 3 `Θ(1)` constant-factor upgrade of Erdős #524:
two-sided `O(L^2)`-precision small-ball bounds for the finite-degree Gaussian
Laplace profile `finiteGaussSmallBall n (Real.exp (-L))`. -/
structure FiniteGaussSmallBallThetaOne : Prop where
  upper : ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
    ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * Real.exp (4 * L) ≤ (n : ℝ) →
      finiteGaussSmallBall n (Real.exp (-L)) ≤
        Real.exp (-(2 / (3 * Real.pi ^ 2)) * L ^ 3 + K * L ^ 2)
  lower : ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
    ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * Real.exp (4 * L) ≤ (n : ℝ) →
      Real.exp (-(2 / (3 * Real.pi ^ 2)) * L ^ 3 - K * L ^ 2) ≤
        finiteGaussSmallBall n (Real.exp (-L))

end Erdos.Problem524
