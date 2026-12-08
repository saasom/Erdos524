# Wave 2 Track C — finite Gaussian small balls

The unconditional theorem `Erdos.Problem524.finiteGaussSmallBallAsymptotic` inhabits the shared `FiniteGaussSmallBallAsymptotic` contract. Import `Erdos.Problem524.FiniteGaussSmallBallAsymptotic` or `Erdos.Problem524`. The two fields are also available separately as `finiteGaussSmallBall_upper` and `finiteGaussSmallBall_lower`.

## Upper bound

`LogTanhIntegral` computes the mass of the logarithmic Cauchy interaction as $I=\pi^2/2$ and bounds its right-endpoint sums. `FiniteUpperQuantiles` samples the explicit reversed quantiles $u_i=2L-2\sqrt{I(i+1)}$. The mass bound controls the loss in each Gram pivot. The sum of the remaining square-root terms gives the cubic coefficient $1/(3I)$.

`FiniteUpperSmallBall` proves the finite grid covariance error and applies the Gaussian transform to the actual profile. The transform supplies the shifted covariance $S+e^{-2L}\mathbf 1$. Its diagonal shift absorbs the entrywise perturbation, so the determinant comparison applies directly to the Cauchy Gram factor. The proof takes $C_0=1$ in the shared resolution condition.

## Uniform lower bound

`FiniteCauchyEnergy` constructs a single weighted Cauchy matrix on the coefficient space. Write $x_i=(i+1)/n$, take the test function $h(s)=(1+s)^{-\alpha}$ with $\alpha>1/2$, and set
$$
 w_i=\frac{1}{\sqrt n\int_0^\infty e^{-x_i s}h(s)\,ds},\qquad
 M_{ij}=\|h\|_2^2\frac{w_i w_j}{x_i+x_j}.
$$

Pairing the shifted exponential sum with $h$ recovers the polynomial exactly. Cauchy–Schwarz and restriction of the squared integral to a half-line give $|Y_n(t)|^2\le g^\top M g$ for every $t\ge0$. The parameter $\alpha$ can approach $1/2$ as the exponent slack decreases.

`CauchyResidualSpectrum` bounds each ordered eigenvalue by an explicit sum of squared real Blaschke products after a rank truncation. `CauchyBlockGrid` builds a padded uniform grid on a logarithmic interval. Its two one-sided sums recover arbitrarily close to the full interaction mass. `CauchyNodeBlocks` repeats and rescales this grid in layers of decreasing multiplicity. `FiniteCauchyNodes` averages the resulting pointwise product bound on every one-indexed coefficient grid, including degrees smaller than the interpolation scale.

`FiniteLowerSmallBall` transports the matrix quadratic form to independent Gaussian coordinates. A square-root weighted eigenvalue sum controls its log Laplace transform with cubic cost. The cutoff at $p=L+2\log L$ gives the uniform lower probability through the finite Gaussian transform inequality in `SpectralSmallBall`.

## Verification

The project check is `/opt/homebrew/bin/lake build Erdos.Problem524`. The off-module axiom audit of both bounds and the assembled theorem reports only `propext`, `Classical.choice`, and `Quot.sound`. Track C has no remaining proof obligation. The almost-everywhere lower-envelope assembly belongs to Track D.
