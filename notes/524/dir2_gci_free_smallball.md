# A finite Gram-matrix proof of the sharp Laplace small-ball exponent

Put \(L=\log(1/\delta)\). Write \(F\) for the Brownian Laplace small-ball
probability in Letwin–Sawhney, and for independent standard normals put
\[
 Y_n(t)=n^{-1/2}\sum_{k=1}^n g_k e^{-kt/n},\qquad
 F_n(\delta)=\Pr\{\sup_{t\ge0}|Y_n(t)|\le\delta\}.
\]
The latter is the positive half of the one-indexed Gaussian polynomial,
including \(x=1\) and its limit at \(x=0\). We prove, as \(L\to\infty\),
\[
 \log F(e^{-L})=-\frac{2}{3\pi^2}L^3+O(L^2\log L).                    \tag{1}
\]
The same estimates hold for \(F_n\) if \(n e^{-4L}/L^4\to\infty\); this
sufficient resolution condition comes from the perturbation estimate below.
The lower bound holds uniformly for all \(n\ge1\). At fixed \(n\), the
polynomial supremum defines a norm on its coefficient space. Scaling its
unit ball in the positive continuous Gaussian density gives
\(F_n(\delta)\sim c_n\delta^n\). The two independent endpoint profiles of
the probabilistic reduction give \(F^2\); the endpoints of a *single* finite
polynomial need not be independent.

## The Laplace Gram matrix

In the complexification of \(H=L^2(0,\infty;ds)\) let \(k_z(s)=e^{-zs}\)
for \(\Re z>0\). Its Gram kernel is \(1/(z+\bar w)\). If \(P\) projects onto
the span of \(k_{a_j}\) at distinct positive nodes, then
\[
 \|(1-P)k_z\|^2=\frac1{2\Re z}
             \prod_j\left|\frac{z-a_j}{z+a_j}\right|^2.                 \tag{2}
\]
Indeed projection off the first kernel with parameter \(a\) subtracts
\(2a/((z+a)(a+\bar w))\) from the Gram kernel. This multiplies the kernel by
\((z-a)(\bar w-a)/((z+a)(\bar w+a))\).
Induct using the next residual kernel vector: its existing scalar factors
at the pivot cancel against its squared norm in the rank-one subtraction.
Distinct positive nodes have positive successive residual norm. Gram–Schmidt
expresses the Gram determinant as the product of the successive squared norms.

Write \(h(v)=-\log|\tanh(v/2)|\). Its mass is
\[
 I=\int_{\mathbb R}h(v)\,dv=4\sum_{k\ {\rm odd},\,k>0} k^{-2}=\pi^2/2. \tag{3}
\]
Expand \(\log((1+x)/(1-x))\) at \(x=e^{-|v|}\) and integrate the positive
series. For the last equality, Parseval applied to the square wave
\(\operatorname{sgn}(\sin x)\) gives the odd square sum from its odd sine
coefficients \(4/(\pi k)\).

## Upper bound by deterministic truncation

With \(Z_u=e^{u/2}Y(e^u)\), the supremum event implies
\(\int_{u_0}^T e^{-u}Z_u^2\,du\le (T-u_0)\delta^2\) for
\(u_0=2\log L,\ T=4L\) and large \(L\). We need only its finite version:
on any \(m\) selected nodes the unweighted sum of the squared \(Y\)'s is
at most \(m\delta^2\). Thus there is no quadrature-limit error.

On \([u_0,2L]\) take density \(\rho(u)=(L-u/2)/I\). Use the points \(u_i\)
at which its cumulative integral reaches successive positive integers, through
the integer part \(m\) of its mass. Then \(m=O(L^2)\). The number in any
interval differs from its integrated density by at most two, by rounding the
two endpoints. For \(j>i\), \(u_j-u_i\ge(j-i)/\rho(u_i)\). Since \(h\) is
decreasing on the positive half-line, comparison of a right Riemann sum with
its integral gives
\[
 \sum_{j>i}h(u_j-u_i)\le I\rho(u_i)/2.                                \tag{4}
\]
This holds also at a last node of zero density. The global spacing is at least
\(1/\max\rho\), so the sum on *both* sides of any single node is at most
\(I\max\rho\le L\).

Let \(G_{ij}=1/(e^{u_i}+e^{u_j})\). From (2),
\[
 -\tfrac12\log\det G=\tfrac12\sum_i(u_i+\log2)+\sum_{i<j}h(u_j-u_i).
\]
By the one-node Schur complement,
\((G^{-1})_{ii}=2e^{u_i}\exp(2\sum_{j\ne i}h(u_j-u_i))\le2e^{4L}\).
Hence \(\lambda_{\min}(G)\ge1/(2m e^{4L})\). Restricting the white noise
to \([0,1]\) subtracts entries \(G_{ij}e^{-e^{u_i}-e^{u_j}}\), each at
most \(e^{-2L^2}\). For \(Y_n\) there is also a right Riemann sum error
at most \(1/n\) per entry since each integrand is decreasing and has
variation at most one. The covariance \(S\) therefore differs from \(G\)
in operator norm by at most \(m(e^{-2L^2}+1/n)\), omitting \(1/n\) for
the continuous transform. Under the stated resolution condition this is
\(o(\lambda_{\min}(G))\). Thus \(S\succeq G/2\) eventually and
\(\det S\ge 2^{-m}\det G\) by conjugating with \(G^{-1/2}\).

Exponential Markov at \(s=1/(2\delta^2)\) bounds the grid event by
\[
 e^{m/2}\det(1+\delta^{-2}S)^{-1/2}
 \le e^{m/2}\delta^m(\det S)^{-1/2}.
\]
In orthogonal coordinates the Gaussian quadratic transform is the product
of the elementary one-dimensional integrals \((1+2s\lambda_i)^{-1/2}\).
By (4), the log bound becomes
\(-\frac12\sum_i(L-u_i/2)+O(m)\). The sum differs from
\(\int_{u_0}^{2L}(L-u/2)\rho(u)\,du\) by \(O(L)\), integrating the interval
discrepancy over the levels of the decreasing integrand. Restoring
\([0,u_0]\) costs \(O(L^2\log L)\). The integral of \((L-u/2)^2\)
on \([0,2L]\) is \(2L^3/3\). This gives the upper side of (1).

## Lower bound by finite-dimensional Sobolev energy

Use \(t=e^u-1,\ u\ge0\), so a single chart includes \(t=0\).
For an arbitrary finite-dimensional real Hilbert space \(E\) take a linear
map \(D:H\to E\) of norm at most \(e\). Set
\[
 K(u)=Dk_{e^u},\quad Ax(u)=\langle x,K(u)\rangle,\quad
 \|f\|_1^2=\int_0^\infty(|f|^2+|f'|^2)\,du .
\]
Both \(K,K'\) have norm \(O(e^{-u/2})\) by substituting \(v=e^us\).
Integrating \(-(f^2)'\le f^2+(f')^2\) from any \(u\) to infinity proves
\(\|Ax\|_\infty^2\le\|Ax\|_1^2\), with constant one.
In the stationary chart one applies this to \(f=e^{-u/2}Z\), so
\(f'=e^{-u/2}(Z'-Z/2)\). By the triangle inequality the energy of \(f\)
and \(\int e^{-u}(Z^2+(Z')^2)\) bound each other by absolute multiples.
The weight controls the evaluation of \(e^{-u/2}Z\).

### Rank estimate including the derivative

For a large parameter \(p\), take \(R=3\log p,\ b=1/p\).
On \([-R,2p]\) take the positive integer quantiles \(v_j\) of the density
\((p-v/2)/I\). Padding the approximation on the left allows parameters
smaller than one. Project onto the \(k_{\exp v_j}\). Its rank is
\(m=\lfloor(p^2+pR+R^2/4)/I\rfloor\).

For complex log parameter \(x+iy\) define
\(h_b(v)=-\log|\tanh((v+ib)/2)|\). For \(|y|\le b\),
\(h_{|y|}\ge h_b\ge0\), since the squared modulus is
\((\cosh v-\cos y)/(\cosh v+\cos y)\). The even function \(h_b\)
decreases from \(O(\log p)\) to zero on the positive half-line.
It has mass \(I+O(b)\): expansion as in (3) gives
\(4\sum_{k\ {\rm odd}}\cos(kb)/k^2\). Bound the change using
\(1-\cos(kb)\le\min(2,k^2b^2/2)\) and split at \(1/b\).
Absolute integrability of the series of terms justifies integration.
Also \(h_b\le h\), with \(h(v)=O(e^{-|v|})\) for \(|v|\ge1\).

Integrating the interval discrepancy of at most two over the superlevel
sets of \(h_b(x-\cdot)\) gives
\[
 \sum_j h_b(x-v_j)\ge
 \int_{-R}^{2p}h_b(x-v)(p-v/2)\,dv/I-O(\log p).
\]
For \(-b\le x\le2p+b\), extend the affine function inside the integral
over the entire line. The convolution is \((p-x/2)(I+O(b))/I\) by
evenness. Removing \(v>2p\) increases it. Removing \(v<-R\) costs
\(O((p+R+1)e^{-R+b})\) by the exponential tail. Thus the sum is at least
\(p-x/2-O(\log p)\), uniformly up to both endpoints. Applying (2) yields
\[
 \|(1-P)k_{\exp(x+iy)}\|\le C p^C e^{-p}
 \quad(-b\le x\le2p+b,\ |y|\le b).
\]
The prefactor \((2e^x\cos y)^{-1/2}\) cancels the product's \(e^{x/2}\).
For \(x\ge2p-b\) one may also drop the product and use \(C e^{-x/2}\).
The kernel is holomorphic into the complex Hilbert space on \(|y|<\pi/2\):
on compact subsets differentiated integrands are bounded in \(L^2\) by a
polynomial in \(s\) times \(e^{-cs}\), \(c>0\). Pair against unit vectors
in Cauchy's formula on circles of radius \(b\). The derivative on the real
axis is bounded by \(p\) times the respective supremum on the circle.

Replace \(K\) by \(DPk_{\exp u}\) to obtain a map \(A_m\) of rank at most
\(m\). Summing squared energy errors over an orthonormal basis of \(E\)
gives the integral of the squared residual vector norms (value and
derivative), by Parseval. Integrate the polynomial-times-exponential
bound on \([0,2p]\) and the squared bound \(O(p^2 e^{-u})\) on
\([2p,\infty)\), using \(\|D\|\le e\). Hence
\[
 \|A-A_m\|_{\rm HS}\le Cp^C e^{-p}.                                  \tag{5}
\]
This estimates the actual half-line derivative energy including its boundary.

Let \(\sigma_i\) be the singular values in this energy norm, equivalently
the square roots of eigenvalues of the finite matrix \(A^*A\).
Choose \(p=q+C_1\log(q+2)\) where \(C_1\) exceeds the polynomial exponent
in (5) plus one. Then (5) is at most \(e^{-q}\) for large \(q\).
If more than \(m\) singular values exceeded \(e^{-q}\), their input span
would meet \(\ker A_m\) nontrivially, contradicting (5). Thus
\[
 N(q)=\#\{i:\sigma_i>e^{-q}\}\le q^2/I+O(q\log(q+2)).                 \tag{6}
\]
For bounded \(q\ge0\) the uniform trace bound
\(\sum_i\sigma_i^2=\int(\|K\|^2+\|K'\|^2)\,du=O(1)\) suffices.

### Independent box and residual

For standard Gaussian \(x\in E\), rotate into the input eigenbasis. Then
\(\|Ax\|_1^2=\sum_i\sigma_i^2\xi_i^2\) with independent standard normals.
Set \(q=L+2\log(L+2)\) and retain the \(K=N(q)\) modes above \(e^{-q}\).
The expected residual energy is at most
\[
 \sum_{\sigma_i\le e^{-q}}\sigma_i^2
 \le\int_q^\infty 2e^{-2s}N(s)\,ds=O((q+1)^2e^{-2q})
 \le\delta^2/8
\]
eventually, by (6). Modes at equality are covered by the integral, and
null modes cost zero. Markov gives residual energy at most \(\delta^2/4\)
with probability at least \(1/2\).

On the retained indices impose
\(|\xi_i|\le r_i=\min(1,\delta/(2\sqrt K\,\sigma_i))\).
Their energy is at most \(\delta^2/4\). The box has the product of the
one-dimensional masses and is independent of the entire residual process.
For \(0<r\le1\), \(\Pr(|g|\le r)\ge2(2\pi)^{-1/2}e^{-1/2}r\).
Thus the negative log cost of both events is at most
\[
 \sum_i\log^+(\sigma_i/\delta)+O(1+K\log(K+2))
 \le\int_0^L N(s)\,ds+O(1+K\log(K+2)).
\]
The contribution \(\sum_{\sigma_i>1}\log\sigma_i\) is bounded by the
trace. If \(K=0\) impose just the tail event. Inserting (6) bounds the
cost by \(L^3/(3I)+O(L^2\log L)\). The embedding gives the supremum
bound, and the same lower probability estimate holds for the energy ball.

### Realization and endpoints

For any finite list of times take \(E\subset L^2[0,1]\) spanned by their
kernels \(s\mapsto e^{-ts}\). Let \(D\) restrict to \([0,1]\), multiply by
\(e^s\), and project onto \(E\). Then \(\|D\|\le e\) and the evaluations
have the Brownian Gram law. The uniform lower bound applies to every finite
list. Let the lists increase to exhaust the nonnegative rationals and use
continuity from above of probability. Integration by parts gives the version
\(Y(t)=e^{-t}B_1+t\int_0^1e^{-ts}B_s\,ds\), continuous on each finite
time interval. Thus the countable supremum gives \(F\), including \(t=0\).

For \(F_n\) project instead onto the step functions on the \(n\) equal cells
and take their normalized indicators as coordinates. At \(t=e^u-1\), exact
cell integration gives \(Ax=Y_n(t)(e^{t/n}-1)/(t/n)\), with multiplier 1
at zero and at least one everywhere. This proves the lower bound uniformly
in \(n\) and finishes (1).

For clarity, the **two-sided finite Gaussian polynomial** in this regime has
twice the logarithmic constant. Here is a coupling just for Gaussian
coefficients which needs no strong approximation theorem. For degree \(2m\)
embed the even and odd groups as independent Brownian increments
\(\sqrt m(B_{j/m}-B_{(j-1)/m})\) of two motions on \([0,1]\).
At \(x=e^{-t/(2m)}\) their kernels are the right endpoints and the midpoints,
respectively, of the cells for \(s\mapsto e^{-ts}\). For either choice the
stochastic sum differs uniformly from \(\int_0^1 e^{-ts}\,dB_s\) by at most
twice the maximum oscillation of \(B\) inside a cell. Indeed, subtract the
constant kernel value on each cell, integrate by parts using Brownian
increments based at its left endpoint, and bound the endpoint term and the
integral term by the oscillation times the kernel variation there. The
variations sum to at most one. The plus and minus combinations divided by
\(\sqrt2\) of the two limiting motions are independent Brownian motions.
Reflection and a union bound give an exceptional probability
\(O(m e^{-c m\delta^2})\) for coupling error above \(\delta/4\).
For odd degree use the preceding even degree, the normalization factor
\(\sqrt{2m/(2m+1)}\), and the extra coefficient whose normalized supremum
is \(|g_{2m+1}|/\sqrt{2m+1}\).
All these exceptional probabilities are \(o(\exp(-C L^3))\) for every
fixed \(C>0\) in the stated resolution regime. Sandwich between \(F^2\)
at fixed constant multiples of \(\delta\), with these additive exceptions.
Thus the two-sided negative log cost is \(4L^3/(3\pi^2)+O(L^2\log L)\).
This argument does not attribute exact independence to the finite endpoints.

## What happens to the spectral count

For the stationary half-line, the count for the Sobolev norm really has the
proposed coefficient. Here is a converse to (6) that avoids a separate
half-line spectral asymptotic. Use \(K(u)=k_{\exp u}\) in \(H\), so the
weighted stationary output is \(f(u)\) and the stationary process is
\(e^{u/2}f(u)\). Define \(N_*(q)\) as the supremum of the singular-value
counts over finite-dimensional input restrictions. Equivalently it is the
maximal dimension of a subspace on which \(\|Ax\|_1>e^{-q}\|x\|\) for
every nonzero \(x\), by finite-dimensional min-max. This is the usual
count for the compact operator, since (5) approximates it in operator
norm. Estimate (6) applies uniformly to \(N_*\).

At each \(L\), choose the input restriction spanned by the upper-bound
grid kernels. Their evaluations still have exactly Gram matrix \(G\).
The energy ball lies in their grid event. The independent-box proof for
this restriction, *before* inserting (6) in the integral, and the upper
grid bound therefore give
\[
 \int_0^L N_*(s)\,ds\ge L^3/(3I)-O(L^2\log L).
\]
The reverse bound follows by integration of (6). For fixed \(0<\eta<1\),
\(N_*(L)\) is at least the average over \([(1-\eta)L,L]\). Divide by
\(L^2\), let \(L\to\infty\), then \(\eta\downarrow0\). Together with (6)
this proves \(N_*(L)\sim L^2/I\). The squared singular values therefore
have count \(\sim\log^2(1/\tau)/(4I)=\log^2(1/\tau)/(2\pi^2)\).
Replacing the energy by the equivalent weighted energy of \(Z,Z'\)
changes singular-value thresholds by constant factors and preserves this
asymptotic. The derivative and value must be taken from the *same* input.
Diagonalizing the two covariance terms separately would not give this proof.

## Passing to the logarithmic lower envelope without the (B)-inequality

This implication uses the endpoint coupling and the increment estimate
from the other part of the campaign. In the paper these are Lemmas 3.1–3.3
and 5.3. They do not use Proposition 4.1. Write \(s_n=(\log\log n)^{1/3}\),
\(d_n(a)=\exp(-a s_n)\), and \(a_*=(3\pi^2/4)^{1/3}\).
For each fixed \(a>0\) and each fixed \(c>0\), (1) gives
\[
 F(c\,d_n(a))^2=(\log n)^{-\beta(a)+o(1)},\qquad
 \beta(a)=4a^3/(3\pi^2).
\]
The coupling error \(O((\log n)/\sqrt n)\) is \(o(d_n(a))\), with
exception probability \(O(n^{-2})\). Sandwiching with two fixed radius
multipliers gives the same exponent for the normalized polynomial supremum.
The deterministic constant coefficient changes that supremum by at most
\(1/\sqrt n\). [Letwin–Sawhney, §§3 and 5](https://arxiv.org/html/2604.19294v1)

* For \(a>a_*\), work in \(N=2^k\le n\le2N\) with relative mesh
  \(\Delta=e^{-As_N}\), \(A>2a\). The increment estimate, off a summable
  \(O(k^{-2})\) exception, bounds the normalized mesh error by
  \(O(\sqrt{\Delta}\sqrt{\log(1/\Delta)+\log\log N})=o(d_N(a))\).
  Over the block \(d_n(a)/d_N(a)\to1\) uniformly by the mean-value theorem.
  The \(O(1/\Delta)=k^{o(1)}\) mesh probabilities (allowing a constant
  radius multiplier) sum over the block to \(k^{-\beta(a)+o(1)}\).
  Summing in \(k\) proves eventual exclusion.
* For \(0<a<a_*\), choose \(1<r<1/\beta(a)\) and
  \(n_j=\lceil\exp(j^r)\rceil\). Fresh blocks have lengths
  \(m_j=n_j-n_{j-1}\sim n_j\). The probability that a fresh polynomial
  has norm at most \(\frac12\sqrt{n_j}d_{n_j}(a)\) is
  \(j^{-r\beta(a)+o(1)}\), since \(d_{m_j}(a)/d_{n_j}(a)\to1\).
  These events are independent and their sum diverges. The old norm is
  almost surely \(O(\sqrt{n_{j-1}\log j})\) eventually: Abel summation on
  both signs bounds it by two random-walk maxima, and the exponential
  maximal bound gives summable exceptions at that threshold with a
  sufficiently large absolute factor. The ratio to the target tends to
  zero, since \(\log(n_j/n_{j-1})\sim rj^{r-1}\) dominates \(s_{n_j}\)
  and \(\log\log j\). Multiplication of the fresh block by its shift
  monomial has sup norm at most one.

Taking countable sequences \(a\to a_*\) on both sides yields the stated
liminf \(-a_*\). Lebesgue measure gives each length-\(m\) binary cylinder
mass \(2^{-m}\); dropping the countable set of dyadics gives the same
almost-sure result for binary digits. This argument uses the cubic law
only at separated logarithmic radii.

## A weaker dilation estimate sufficient for the inverse normalization

The error in (1) exceeds the change in its main term at a fixed radius
multiplier. Subtracting two copies of (1) cannot justify the inverse
continuity used in Theorem 1.1. One can instead prove the following local
lower slope, sufficient for the mesh and block arguments. This optional
argument uses ordinary log-concavity of marginals. It is independent of
the proof of (1).

Fix large \(L\) and sample the log parameters on \([2\log L,L/2]\) at
spacing \(4I/L\). There are \(k\asymp L^2\) samples. As above the sum of
\(h\) about any node is at most \(L/4\), so
\(\operatorname{tr}(G^{-1})\le 2k e^L\). The restriction to \([0,1]\)
has covariance \(S\succeq G/2\), using \(ke^{-2L^2}\) for the perturbation.
For any larger finite list of times including these samples, represent its
evaluations by standard normal input \(X\) on the span of the kernels, of
dimension \(d\). Write \(C\) for its symmetric convex unit supremum ball.
On \(rC\), with \(|\log r+L|\le1\), the projection onto the \(k\) sampled
kernel directions satisfies
\[
 \|P X\|^2=y^\top S^{-1}y\le 4k^2e^L r^2=o(1),
\]
where \(y\) lists the selected evaluations. This follows from the projection
formula for a full-row-rank sampling matrix.

For any unit direction the conditional second moment on \(rC\) is at most
one. Indeed, slicing perpendicular to that direction gives the standard
one-dimensional density times a weight \(w(t)\) that is even and log-concave:
integrate the jointly log-concave function
\(1_{rC}(t,z)e^{-\|z\|^2/2}\) in \(z\). Thus \(w\) decreases in \(|t|\).
The covariance of \(w(t)\) with \(t^2\) under the standard normal is
nonpositive, as seen by multiplying opposite-signed differences at two
independent samples and averaging. Divide by the positive mean weight.

For completeness the marginal log-concavity fact here follows by integrating
one scalar variable at a time. At two fixed parameter values take slices
\(f,g\) with positive integrals \(a,b\); if either vanishes the assertion
is immediate. Match their normalized cumulative masses by the increasing
map \(T\). On the interior intervals of positive density,
\(T'=(f/a)/(g(T)/b)\), by ordinary inverse differentiation; finite
log-concave functions are continuous on the interior of their positive
intervals. For \(0<\theta<1\) the intermediate slice at
\((1-\theta)x+\theta T(x)\) is at least
\(f(x)^{1-\theta}g(T(x))^\theta\). The Jacobian is at least \((T')^\theta\)
by weighted AM–GM. Integrating gives \(a^{1-\theta}b^\theta\).
Endpoints have zero integration mass. In the applications all integrated
slices are finite by the Gaussian factor; in dimension one the transverse
integration is empty. This also proves ordinary log-concavity in the
*linear* radius parameter for the mass of \(rC\), by joint convexity of
the constraint \(|\langle x,k_i\rangle|\le r\).

Changing variables in the \(d\)-dimensional density gives
\[
 \frac{d}{d\log r}\log\Pr(X\in rC)
   =d-\mathbb E(\|X\|^2\mid X\in rC)\ \ge k-o(1).
\]
Differentiation is valid by Gaussian domination locally in \(r>0\).
Use the projection estimate on the first \(k\) directions and the conditional
moment bound on the other \(d-k\). Integrate before taking increasing finite
lists exhausting a dense set. The constants are uniform in the list. Thus
\[
 \log F(r_2)-\log F(r_1)\ge c L^2\log(r_2/r_1)
 \quad(e^{-L-1}\le r_1\le r_2\le e^{-L+1}).                           \tag{7}
\]
In particular a fixed relative shrink gives the \(\exp(-c_\eta L^2)\)
saving needed over the geometric mesh. The small-ball probability is
positive by (1) and monotonicity. Ordinary log-concavity in radius passes
to the finite-list limit and gives continuity on positive radii. It tends
to one since the integration-by-parts representation bounds the supremum
by \(\sup_{[0,1]}|B|\); it is strictly below one from the \(t=0\) marginal.
A plateau would force a nonpositive slope thereafter by concavity of
\(\log F\), hence strict increase. For \(y=F(e^{-L})\) and
\(|\sigma|=o(L^2)\), first use (7) at log-radius increments \(\pm1\) to
bracket \(F^{-1}(ye^\sigma)\), then apply it inside that bracket to get
\[
 |\log F^{-1}(ye^\sigma)-\log F^{-1}(y)|\le |\sigma|/(cL^2).
\]
These estimates supply the inverse stability and fixed shrink actually used
in §5; the asymptotic *value* of the local slope in Proposition 4.1 is
stronger. The Lean route for this alternative would require one-dimensional
monotone transport for the marginal lemma, finite-dimensional differentiation
under the Gaussian integral, and the coarse-grid Gram bound. The ordinary
log-concavity argument is confined to this optional inverse result.
[Letwin–Sawhney, §§4–5](https://arxiv.org/html/2604.19294v1)

## Lean boundary

The Lean files prove weighted grid truncation, the diagonal Gaussian Laplace
transform bound, spectral synthesis of an arbitrary finite PSD law, the
spectral event upper bound, exact box/tail factorization, the half-probability
trace estimate and the resulting spectral ball lower bound. Spectral synthesis
uses the existing #1144 finite Gaussian Gram pushforward, including singular
covariances. The Sobolev file gives the interval estimate with its terminal value, the
constant-one decaying half-line estimate, and a variable-mesh difference-energy
version. The Laplace Gram file proves the real finite residual-kernel expansion,
the resulting triangular Gram factor and the exact Cauchy grid determinant.

The complex extension of the residual formula, node counting and analytic rank estimates,
realization and limits, and the two almost-sure arguments above are paper
proofs. No Lean declaration in this change asserts (1) or an almost-sure
solution of #524. The small-ball proof needs neither a Gaussian comparison
principle nor a stochastic independence assertion about disjoint time windows.

Verification in this worktree: `/opt/homebrew/bin/lake build Erdos.Problem524`
passed. Targeted `#print axioms` checks on all 19 new public declarations
returned only `propext`, `Classical.choice`, and `Quot.sound`.
