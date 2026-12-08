# Wave 3 Sprint 1 · determinant and finite Gaussian upper bounds

The aggregate import `Erdos.Problem524` exposes both Sprint 1 theorems. Write
$a=\sqrt{\pi^2/2}$. The constants in the proofs are

| Lean theorem | Constants and range |
| --- | --- |
| `cauchyDetUpper` | $C=50,\ u_0=2$, all finite configurations in the half-line |
| `finiteGaussSmallBallThetaOne_upper` | $K=4+a,\ L_0=\max(2,a),\ C_0=1$ |
| `finiteGaussSmallBall_quantile_upper` | Same exponent already for $n\ge e^{4L}$ |

**Uniform determinant.** The regularization uses the first $\lfloor u\rfloor+1$
odd rates. Its diagonal lies in $[\log u,\log u+4]$ and its integral in
$[\pi^2/2-1/u,\pi^2/2]$. For each rate $k$, the features
$F_t(s)=\mathbf1_{s>t}e^{-k(s-t)}$ have Gram kernel
$e^{-k|t-t'|}/(2k)$. The ramp $R(s)=(w-s)\mathbf1_{0<s\le w}$ gives
$k\int R F_t\ge w-1-t$ even beyond its support. Completing a square and
summing over the rates bounds the energy by $w^3/(12\int h)$, with
$w=u+\log u+5$. Equal rows handle repeated nodes. [Lean proof](../../Erdos/Problem524/CauchyPotentialUpper.lean)

**Deterministic witness.** For $m=\lfloor u^2/(2\pi^2)\rfloor$, Lean uses
$t_i=u-2a\sqrt{i+1}$, $0\le i<m$. At a pivot, earlier nodes have
separations at least $d,2d,\ldots$, where $d=a/\sqrt{i+1}$.
Each odd exponential lies above its tangent on each centered cell. Integration
therefore bounds the interaction sum by $\pi^2/(4d)-\tfrac12\log(2/d)$.
The omitted half-cell supplies the logarithm needed for the cubic at
$u+\log u$. [Midpoint inequality](../../Erdos/Problem524/LogTanhIntegral.lean) · [Witness theorem](../../Erdos/Problem524/CauchyPotentialWitness.lean)

The audit’s midpoint-in-mass nodes also satisfy the estimate on paper. In
reverse order their roots are $r_i=\sqrt{i+\beta}$, with
$\beta=\{u^2/(2\pi^2)\}+1/2$. Rationalizing the gaps gives the same bound
with $d=a/r_i$. The logarithm of the scaled squared pivot is at least
$a r_i+\log(r_i/a)$. Since $r_i\ge\sqrt{i+1}-1$ and
$r_i\ge\sqrt{(i+1)/2}$, the sum loses at most a constant per node
relative to the endpoint-grid lower estimate. The Lean witness uses the
endpoint formula above.

**Finite Gaussian comparison.** Original sampling times start at $2L$. The
existing covariance comparison then costs at most $1/n+e^{-4L}$ per entry.
The half-cell gain pays for the dilation by $2L$, and the regularized
Gaussian determinant absorbs the entrywise error. [Lean proof](../../Erdos/Problem524/ThetaOneUpper.lean)

The independent extension also has a certified half-probability tail box
with $C_1=2$ for any finite tail length. Reflection at the first crossing
controls the weighted prefixes, and Abel summation controls every $s\ge L$.
The product-space box has probability at least half the original small ball.
At extension length $M/n\ge10L$ the scaled covariance error is at most
$L/n+e^{-20L^2}$. The suggested unweighted Sobolev trace grows with $n$ at fixed $L$ because
its profile-square contribution is $\tfrac12\sum_{j=1}^{M-n}e^{-2jL/n}/j$.
[Extension lemmas](../../Erdos/Problem524/GaussianTailExtension.lean)

**Verification.** Build with `/opt/homebrew/bin/lake build Erdos.Problem524`.
The Problem524 sources have zero `sorry`. The endpoint and witness axiom
audits report only `propext`, `Classical.choice`, and `Quot.sound`. The
matching small-ball lower bound and almost-sure constant-factor assembly
belong to the remaining campaign work.
