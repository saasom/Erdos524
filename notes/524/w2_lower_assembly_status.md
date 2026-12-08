# Wave 2 Track D — probabilistic lower envelope

`Erdos.Problem524.erdos524_lowerEnvelope_of_smallBall` proves the real liminf
equality on Lebesgue-almost every point of `Ioo 0 1`. Its only premise is
`FiniteGaussSmallBallAsymptotic` from the shared interface.
`erdos524_lowerEnvelope_bounds_of_smallBall` gives the eventual lower and
frequent upper bounds for all separated exponents on the same full-measure set.
Track C supplies the premise for an unconditional theorem.

## Single-degree comparison

* `TwoEndpointTransfer.lean` identifies the normalized polynomial maximum with
  the maximum of the two endpoint suprema. `poly_endpoint_div_sqrt` evaluates
  each endpoint using the precise weights of `finiteGaussPoly`.
* `GaussianProfileTail.lean` proves half-line truncation for products of
  unit sub-Gaussian inputs. The signs and the Gaussians share the pathwise Abel
  step in `FiniteLindeberg.lean`. In `EndpointMesh.lean` the derivative is
  another Laplace profile with coefficients multiplied by `-k/n`. Abel
  summation controls it at every nonnegative time by weighted prefix sums at
  time zero. Each normalized prefix has variance proxy at most one.
* `ContinuumComparison.lean` recovers the continuum event from a regular
  time grid and applies `linearBoxComparison` with `meshQuarticBudget`. For
  degree near `n`, put `t = log n`. For every fixed positive exponent and
  multiplier, the radius eventually exceeds `1/t`. The proof uses cutoff
  `4 t⁴`, derivative threshold `t` and grid spacing `1/(16 t²)`. This gives
  at most `2(64 t⁶ + 1)` tests over both endpoints.
* `GaussianEndpointPairing.lean` rotates adjacent Gaussian pairs to their
  normalized sums and differences. The rotated coefficient vectors have
  exactly the product law, giving the square in `gaussianPairs_smallBall`.
  The weight differences telescope on the whole unit interval. If the
  affected coordinates have absolute value at most `B`, the error of each
  normalized even-degree profile is at most `B/√(2m)`.
* `twoEndpointComparison_relative` in `SingleDegreeTransfer.lean` gives the
  two-sided sandwich at radii `(1 ± ρ)r`, for every fixed `0 < ρ < 1`,
  with additive error at most `exp (-(log n)/2)` eventually. The Gaussian
  degree is `n / 2` with natural division. Deleting the last sign in odd
  degree costs at most one in the unnormalized maximum.
* `LowerEnvelopeScale.lean` checks the upper interface's degree budget after
  halving and rounding. Squaring the two Gaussian estimates gives the
  logarithmic exponent `β(a) = 4a³/(3π²)` at every fixed positive radius
  multiplier. `LowerEnvelopeComparison.lean` absorbs the transfer error.

## Degree schedules and almost-sure assembly

`MaximalIncrements.lean` proves the weighted walk maximal inequality by
reflecting all signs after the first crossing. Abel summation for both signs
then bounds a full window of polynomial increments by a tail probability
of at most `8 exp (-u²/(2H))`, where `H` is the window length.

`DenseBlocks.lean` covers `[2^k, 2^(k+1))` with regular windows. For
`β(a) > 1` it spends a fraction `δ = (β(a)-1)/4` of the available exponent
on a mesh of `ceil(k^δ)` windows. The resulting summable majorant is a
constant times `k^(δ-p)`, with `p = β(a)-δ`.

`SparseBlocks.lean` uses integer cuts `N_j = 2^(j(1+ceil(j^δ)))`. For
`β(a) < p < 1`, the proof chooses `δ = (1/p-1)/2`, so `(1+δ)p < 1`.
The fresh-block probabilities dominate a divergent power series. The
multiplicative gap is at least `2^(j^δ)`, which makes the old-prefix
exceptions summable. `LowerEnvelopeBorelCantelli.lean` groups the actual
disjoint sign coordinates, proves mutual independence and applies both
Borel–Cantelli lemmas. `LowerEnvelopeFinal.lean` takes the countable
intersection over rational exponents and pulls the result back by
`measurePreserving_binaryCode`.

## Verification

Build the import target with `/opt/homebrew/bin/lake build Erdos.Problem524`.
With that target imported, audit the two endpoints using

```lean
#print axioms Erdos.Problem524.erdos524_lowerEnvelope_bounds_of_smallBall
#print axioms Erdos.Problem524.erdos524_lowerEnvelope_of_smallBall
```

The aggregate build passed. Both endpoint audits returned exactly
`[propext, Classical.choice, Quot.sound]`. The targeted audits covered 49
declarations across the reduction and the shared truncation proof.
