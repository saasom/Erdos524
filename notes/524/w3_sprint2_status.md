# Wave 3 Sprint 2 — finite-degree lower bound

`finiteGaussSmallBallThetaOne_lower_of_cauchyUpper` in
[`ThetaOneLower.lean`](../../Erdos/Problem524/ThetaOneLower.lean) proves the lower field
of `FiniteGaussSmallBallThetaOne` from the shared hypothesis `CauchyDetUpper`.
For all sufficiently large $L$ and $n \ge C_0 L^6 e^{4L}$, the bound is
$\exp(-2L^3/(3\pi^2)-KL^2)$. All random observables use the same finite vector
of independent standard Gaussian coefficients.

- [`gaussian_cube_collision`](../../Erdos/Problem524/CubeCollision.lean) gives the
  factor $1/[4(3\sqrt{2\pi e})^k\sqrt{\det(I+ZZ^\top)}]$ and both good witnesses
  for the normalized difference. The proof counts half-open cubes by their
  disjoint volume and permits singular covariance.
- [The long chart](../../Erdos/Problem524/LongAnalyticChart.lean) bounds the expected
  supremum of the Taylor residual over all slabs starting at $b$ by
  $C e^{-b/2}2^{-d}$, where $d$ counts retained coefficients. Taking $d=0$
  bounds the whole tail. [The cosine mesh](../../Erdos/Problem524/CosineMesh.lean)
  controls each retained polynomial with $O(d)$ evaluations.
  [The short chart](../../Erdos/Problem524/ShortAnalyticChart.lean) bounds its expected
  uniform residual by the exponential-series tail at $L$.
- [The joint observation estimate](../../Erdos/Problem524/ChartCollision.lean)
  applies one collision to the long mesh and the short coefficients. The Schur
  complement and Hadamard inequality account for the short block. The finite
  mesh covariance differs from the truncated continuum covariance by at most
  $L/n$ per entry. The omitted continuum tail is positive semidefinite.
  [Principal-minor expansion](../../Erdos/Problem524/PrincipalMinorDet.lean)
  applies the shared determinant bound at $2L-\log L+\log 16$. The moving
  cutoff leaves the cubic coefficient intact and costs $O(L^2)$.

The aggregate target passes with `/opt/homebrew/bin/lake build Erdos.Problem524`.
The `#print axioms` audit of the endpoint and supporting theorems (43 declarations)
reports only `propext`, `Classical.choice`, and `Quot.sound`.
