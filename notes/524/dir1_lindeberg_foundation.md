# A finite-dimensional replacement for the strong approximation in #524

## The comparison to prove

Write $S_n^\sigma(t)=n^{-1/2}\sum_{k=1}^n\sigma^k\xi_k e^{-kt/n}$, for
$\sigma=\pm1$ and independent fair real signs. Write $H_n=\max_\sigma
\sup_{t\ge0}|S_n^\sigma(t)|$. The substitution $x=\sigma e^{-t/n}$
covers both punctured half intervals, including the endpoints. At zero the
one-indexed polynomial vanishes. Thus $H_n=M_n/\sqrt n$ exactly.

Use two independent isonormal families on $L^2[0,1]$, and put
$Y^\sigma(t)=W^\sigma(e^{-t\cdot})$. Concretely, on the countable kernels
used below take the mean-square convergent series of inner products with a
fixed orthonormal basis times independent standard normals. Parseval gives
the joint Gaussian law with kernel
$K(s,t)=\int_0^1e^{-(s+t)v}\,dv$. The analytic versions constructed below
extend the countable evaluations. This also identifies the probability $F$
in the question by equality of Gaussian laws on rational times and continuity.
No pathwise approximation of partial sums is needed.

Let $L=(\log\log n)^{1/3}$, $C_*=(3\pi^2/4)^{1/3}$. All estimates below
are eventual, with $n>e$. For fixed $0<\rho<1$ and radii $r=r_n$ with
$\log(1/r)\asymp L$, the output is
$$
 F((1-\rho)r)^2-e_n \leq \Pr(H_n\leq r)
       \leq F((1+\rho)r)^2+e_n,\qquad e_n=n^{-1+o(1)} .
$$
The little-oh is uniform over a dyadic block when the two constants in
$\asymp$ are fixed. This is a comparison of probabilities at each degree.
It suffices in both applications of Borel–Cantelli. For logarithmic
thresholds take $r=e^{-(C_*\pm\eta)L}$, with $0<\eta<C_*$.
Larger tolerances in the limit statement follow by monotonicity. The
inverse-scale result takes $r$ a fixed positive multiple of $b_n=
F^{-1}((\log n)^{-1/2})$.

## Truncating both endpoints

Put $T=r^{-2}\log^4 n$, $u=\rho r/16$. Then
$\log T=2\log(1/r)+4\log\log n=o(\log n)$. For a prefix ending at
$m\le n$ the variance proxy at $T$ is at most
$$
 n^{-1}\sum_{k=1}^m e^{-2kT/n}
 \leq \int_0^{m/n}e^{-2Tv}\,dv \leq (2T)^{-1}.
$$
The first inequality uses the right endpoints. It holds even for $T>n$.
If a constant coefficient is retained, it adds exactly $1/n$ to the
proxy and at most $1/\sqrt n=o(r)$ to the norm. An upper bound
$1/(2T)+1/n\le 1/T$ then requires $2T\le n$, which holds eventually.

For $t\ge T$, multiply the weighted terms at $T$ by the decreasing
sequence $e^{-k(t-T)/n}$. Abel summation bounds the absolute sum by the
largest absolute weighted prefix at $T$. Each nonempty prefix has
two-sided tail at most $2e^{-Tu^2}$ by the weighted Hoeffding inequality.
The union over both signs and all prefixes costs at most $4(n+1)e^{-Tu^2}$.
Here $Tu^2=(\rho/16)^2\log^4 n$. This is smaller than
$e^{-c_\rho\log^3 n}$ and smaller than every fixed inverse power of $n$.
Gaussian coefficients satisfy the same estimate. The sign processes
need no independence for this union bound.

## Discretizing the retained time interval

A direct equally spaced grid works. A first derivative of a sign profile has
variance proxy at most $n^{-1}\sum(k/n)^2\le1$; its second derivative is
bounded deterministically by $\sqrt n$. Sample the derivative at spacing
$n^{-1}$ including the endpoints. Except on an event of probability
at most $4(2+nT)e^{-\log^4 n/2}$, the first derivatives are bounded by
$D=\log^2 n+1$ everywhere. On a time grid of spacing at most $u/D$
the oscillation costs $u$. Its size is
$m\le2+TD/u=O_\rho(r^{-3}\log^6 n)$.
Using a deterministic first derivative bound of $\sqrt n$ on the final
grid would lose the replacement rate. For the Gaussian target the
following analytic construction gives both mesh and tail controls.

### A polynomial-size grid in log$1/r$

One can use a substantially smaller grid for the actual small-box event.
Here the error is relative near the box boundary. For each interval
$[a,2a]$, $a=2^j\ge1$, set $t=3a/2+az, |z|\le1/2$. For $[0,1]$
use $t=1/2+z$. Take all whole dyadic intervals through $T$, rounding
the truncation up to a dyadic endpoint $T'\in[T,2T]$.
The Taylor coefficients in $z$ have kernels
$$
 h_l(v)=e^{-3av/2}(-av)^l/l!,\qquad |h_l(v)|\le e^{-av/2}.
$$
The first interval has kernels $e^{-v/2}(-v)^l/l!$ bounded by one.
The coefficients are sub-Gaussian with proxy at most 1 on every interval,
for either the signed atomic sum or the isonormal family. On $[a,2a]$
the proxy is also at most $1/a$, by integration or the decreasing
right-endpoint sum. For the target the kernel series converges in $L^2$;
the scalar random series agrees with the prescribed Gaussian evaluations
a.s. on a countable dense set. The coefficient tails give absolute uniform
convergence on $|z|\le1/2$ a.s. on each interval. Adjacent versions agree
at the common endpoint, giving continuity and measurability of the supremum.

Set $D=1+\log^2 n$. With failure
$O((1+\log T)e^{-D^2/2})$ all retained coefficients of *all orders*
satisfy $|c_l|\le D+l$, by summing the two-sided tails over $l$,
intervals and signs. After degree $p$ the remainder is at most
$2^{-p}(D+p+2)$, by the geometric series. Choose the first $p\ge1$
for which this is at most $u/4$. Then
$p=O(1+\log D+\log(1/u))$ since $p+2=O(2^{p/2})$.
On the unit-length $z$-interval, Markov's polynomial inequality gives
$\|P'\|_\infty\le2p^2\|P\|_\infty$.
Use a grid containing both endpoints with gap at most
$u/(8rp^2)$. If its values of the original process are bounded by
$b\le2r$, the polynomial maximum is at most
$(b+u/4)/(1-u/(4r))$. Adding the remainder costs less than $2u$
in total above $b$. The reverse implication (supremum to grid) is exact.
This uses norms of the approximating polynomial on its own interval.
Complex analyticity alone would not justify interpolating small values
between widely separated nodes.

There are $O_\rho((1+\log T)p^2)$ test times, hence
$O_\rho((1+\log\log n)^3)=O_\rho((1+\log(1/r))^9)$
under the displayed scale assumption. Constants in the latter estimate
also depend on the comparability constants for the radius. This is an
upper bound, with no claim of optimality. A single global Chebyshev grid
on $[0,T]$ does not give this count by the argument above.

For the target tail apply the same series on intervals starting at
$a=2^jT'$, $j\ge0$. If $|c_l|\le u(1+l)/4$ for all $l$, the entire
interval is bounded by $u$ since $\sum(1+l)2^{-l}=4$.
The failure bound summed over intervals and orders is
$4\sum_{j,l\ge0}\exp(-2^j T'u^2(1+l)^2/32)
=O(\exp(-Tu^2/32))$ as $Tu^2\to\infty$. These estimates use only the
Gaussian kernels, including in the construction of the continuous version.

## Replacing the finite vector

Let $d=2m$, and let column $a_k\in\mathbb R^d$ have entries
$n^{-1/2}\sigma^k e^{-kt_i/n}$. Use a smooth box sandwich with
$1_{\|z\|_\infty\le b}\le H(z)\le1_{\|z\|_\infty\le b+u}$.
For example multiply smooth scalar upper and lower cutoffs in each
coordinate, translated and dilated from a fixed smooth step of unit width.
Every mixed derivative of order $j\le4$ is bounded by $A_j u^{-j}$
independently of $d,b$. At most $j$ differentiated factors
need a derivative bound. Undifferentiated factors lie in $[0,1]$.
Alternatively scale the whole vector by $1/r$ and use one fixed smooth
bump with inner and outer radii $b/r,(b+u)/r$. Only fixed relative
margins are needed here. This is the compact-bump convention in Lean.

Condition on the sum of the other columns in each hybrid. For
$f(v)=H(z+va_k)$, the fourth derivative is bounded by
$A_4 u^{-4}\|a_k\|_1^4$. The scalar Taylor polynomial through degree
three has identical expectations for a fair sign and a standard normal,
with moments $1,0,1,0$ in degree order. The absolute remainders sum to
at most $A_4 u^{-4}\|a_k\|_1^4(1+3)/24$. The normal fourth moment
equals three by integration by parts against the normal density. Summing
over the $n$ replacements gives
$$
 |\mathbb EH(S)-\mathbb EH(G)|\le A_4 d^4/(6nu^4).
$$
The cutoff faces may include equality. All comparisons enlarge the outer
radius, and no anti-concentration estimate at a face is required.

For $v=s+t\ge0$, the within-sign endpoint Gram entry is the right
Riemann sum for $K(s,t)$. Its deficit is between zero and
$(1-e^{-v})/n$ by subtraction from the left sum. This includes $v=0$,
where the integral is one. The cross entry is
$n^{-1}\sum_{k=1}^n(-1)^k e^{-kv/n}$. Alternating decreasing terms
give absolute value at most $1/n$, for either parity, including at zero.
The two actual Gaussian endpoint profiles share coefficients. Independence
belongs to the block diagonal target covariance.

For completeness let $G,Z$ be independent Gaussian mesh vectors with
the actual and target Grams. Interpolate by
$X_\theta=\sqrt\theta G+\sqrt{1-\theta}Z$. Differentiating
the expectation of the test on $0<\theta<1$ and integrating by parts
in independent standard normal coordinates gives derivative
$\frac12\sum_{ij}(\Sigma_G-\Sigma_Z)_{ij}\mathbb E\partial_{ij}H(X_\theta)$.
Finite Gram factorizations suffice even for duplicate nodes or a singular
matrix. Bounded derivatives justify differentiation locally; bounded
continuity gives the endpoints. Thus the error is at most
$A_2d^2/(2nu^2)$. No inversion of a nearly singular sampled covariance
matrix occurs. This is an additive smooth-test estimate, not a claim
about total variation or a simultaneous coupling of all degrees.

To assemble the upper comparison, test at inner radius $r$, enlarge by
$u$ for smoothing and by at most $2u$ to recover the target supremum.
For the lower comparison, start with the target supremum at $r-3u$,
smooth its grid indicator out to $r-2u$ on the sign side, then use the
sign interpolation bound and the tail estimate. All grid thresholds are
positive and at most $2r$. The analytic and truncation exceptions are
superpolynomially small. Both smooth-test errors are $n^{-1+o(1)}$;
$\log d,\log(1/u)=o(\log n)$ for either mesh. This proves the stated
sandwich, using independence of the two target copies for the square.

## Two different Borel–Cantelli arguments

At $r=e^{-aL}$, the leading small-ball theorem gives
$F(cr)^2=(\log n)^{-4a^3/(3\pi^2)+o(1)}$ for every fixed $a,c>0$.
The critical exponent is one at $a=C_*$. Thus the comparison error is
little-oh of $F(cr)^2$ for each fixed $a$. The intermediate inequality
$(\log n)^{-100}\ll F(r)^2$ requires $4a^3/(3\pi^2)<100$;
the direct $n^{-1+o(1)}$ comparison works for every fixed $a$.

* **Eventually above.** At $N=2^k$ take relative degree spacing
  $\Delta=e^{-AL_N}$, $A>2a$ at the logarithmic threshold and
  $A>2C_*$ at the inverse scale. A geometric grid with factor
  $1+\Delta/2$, rounded down, has $O(1/\Delta)$ points and gaps at
  most $\Delta N$ on $[N,2N]$ eventually, since $N\Delta\to\infty$.
  Include both endpoints. Each such gap is contained in a window of
  length $2\lceil\Delta N\rceil$ from a regular cover of spacing
  $\lceil\Delta N\rceil$. Within a window Abel bounds an increment
  norm by twice the maximum absolute walk displacement from the left
  end, for each of the two walks. The exponential maximal inequality
  gives a block failure $O((\log N)^{-2})$ at threshold
  $E=O(\sqrt{\Delta N(\log(1/\Delta)+\log\log N)})$, by a union bound
  over $O(1/\Delta)$ windows. Indeed the one-sided maximal estimate
  for length $h$ is $\exp(-v^2/(2h))$, by stopping the exponential
  supermartingale at its first crossing. Choose the absolute multiplier
  in $E$ to dominate both the window count and $2\log\log N$.
  This is summable in $k$ and $E=o(\sqrt N r_N)$.
  Normalizations at neighboring degrees have ratio tending uniformly
  to one (elementary for the logarithmic scale, inverse stability for $b_n$). If $a>C_*$, the sum over the grid is
  $k^{-4a^3/(3\pi^2)+o(1)}+N^{-1+o(1)}$, summable. For the inverse
  scale, reserve a fixed fraction of the slack in $1-\eta$ at each
  of the comparison steps. The needed estimate is
  $F((1-c)b_n)^2\le(\log n)^{-1}\exp(-c' L_n^2)$ for fixed
  $0<c<1$, with $c'>0$ depending on $c$. Then the mesh cost is
  $O(k^{-1}\exp(AL_N-c'L_N^2))$, summable by the integral test
  with variable $\log k$. A cubic asymptotic with a remainder
  larger than $L^2$ does not by itself supply this fixed-relative-radius
  gain. The paper proves it by an additional Gaussian argument.
* **Infinitely often below.** Put $N_j=\lceil\exp(Aj(\log(j+1))^{1/3})\rceil$,
  $A>2C_*$, and $m_j=N_{j+1}-N_j-1$. Eventually $m_j>0$,
  $m_j/N_{j+1}\to1$, and $\log m_j\sim Aj(\log j)^{1/3}$.
  The old polynomial contributes a.s. $O(\sqrt{N_j\log\log N_j})$
  by the walk upper bound. Dividing by $\sqrt{N_{j+1}}b_{N_{j+1}}$
  gives $\exp((C_*-A/2+o(1))(\log j)^{1/3})=o(1)$.
  Apply the comparison at degree $m_j$ to the reindexed fresh
  polynomial, dropping its constant coefficient at cost one. Its event
  of being at most $(1+\eta/2)\sqrt{m_j}b_{m_j}$ has probability at
  least $F(b_{m_j})^2-m_j^{-1+o(1)}\gg1/(j(\log j)^{1/3})$,
  by taking the relative comparison slack small enough. The events
  concern disjoint original coefficient blocks and are independent.
  Their probabilities have divergent sum. Multiplication by
  $x^{N_j+1}$ is a contraction in supremum norm, including at negative
  $x$. This direction only needs an upper bound on the full norm on
  a fresh small-ball hit. Removing the power before applying the transfer
  avoids comparing a polynomial with missing low moments to $K$.
  Inverse stability gives $b_{m_j}/b_{N_{j+1}}\to1$. For the
  logarithmic threshold $0<a<C_*$ direct scale stability suffices
  and the series behaves as $j^{-4a^3/(3\pi^2)+o(1)}$.
  Apply the two conclusions on a countable sequence of tolerances
  decreasing to zero.

These degree schedules and the inverse stability inputs are from Sections
4–5. The finite comparison above replaces the use of Section 3 at a
single degree in each direction. [Letwin and Sawhney, Sections 3–5](https://arxiv.org/html/2604.19294v1#S3)

## The upper envelope and its scalar input

For $d_n=\sqrt{2n\log\log n}$, use the eventual/frequent formulation
of the scalar absolute walk LIL. Abel bounds $M_n$ by the larger
running absolute maximum of the ordinary and alternating walks. The
endpoint $x=1$ gives the converse inequality for the ordinary walk at
time $n$. Since $d_n$ eventually increases to infinity, an eventual
walk upper bound carries over to the running maximum, including the finite
prefix. Deterministic alternating flips preserve the product measure.

Here is an elementary proof of the remaining scalar input. For $c>1$
choose $1<q<c^2$ and $n_j=\lfloor q^j\rfloor$. The exponential
maximal inequality above gives
$\Pr(\max_{k\le n_{j+1}}|S_k|\ge c d_{n_j})
\le2j^{-c^2/q+o(1)}$. Summation proves the eventual upper bound.
For $0<c<1$, choose $q>1$ large enough that
$c+2/\sqrt q<\sqrt{1-1/q}$, then take $b$ strictly between these
two values. The preceding upper bound makes
$|S_{n_{j-1}}|\le2d_{n_{j-1}}$ eventually. It suffices to hit
$b d_{n_j}$ with the independent increment of length $h=n_j-n_{j-1}$.

To check the moderate deviation without an Esseen black box, put
$v=b d_{n_j}$, $m=(v+2\sqrt h)/h$ and $\lambda=\operatorname{arctanh}m$.
Eventually $0<m<1$. Under exponential tilt by $\lambda S_h$
the increment has mean $hm$ and variance $h(1-m^2)\le h$.
Chebyshev puts probability at least $3/4$ in
$[v,v+4\sqrt h]$. On that interval the density of the original law relative to the tilted law is at least
$\exp(h\log\cosh\lambda-\lambda(v+4\sqrt h))$. Since $v/\sqrt h=O(\sqrt{\log j})$,
Taylor expansion at zero gives exponent
$-v^2/(2h)+O(1+v/\sqrt h+v^4/h^3)$.
The probability is at least $j^{-b^2/(1-1/q)+o(1)}$ and has
divergent sum. Independence and the second Borel–Cantelli lemma yield
infinitely many hits. Eventually each such hit gives $S_{n_j}\ge c d_{n_j}$.
A countable intersection in $c$ proves the LIL. In particular no
polynomial dependence on $n_j$ may be lost in this moderate deviation.

## Lean boundary and handoff

* `BinaryDigits.lean` proves reconstruction via `Real.ofDigits`, the
  exact sign identity, the Lebesgue pushforward on the open interval,
  and product-law invariance under an arbitrary coordinate flip mask.
  Exponent one uses coordinate zero. Dyadics use terminating expansions.
* `UpperEnvelope.lean` proves `binary_upperEnvelope_of_walkLIL`.
  Its single premise is `∀ᵐ w ∂mu, WalkLIL (coefficients w)`, with
  inequalities about ordinary scalar sums only. The exponential maximal
  and tilted-block proof of that premise above is mathematical work
  outside the compiled theorem.
* `FiniteLindeberg.lean` proves the scalar quartic remainder, actual
  product-law replacement, and `smoothBoxReplacement` for arbitrary
  finite arrays, with budget proportional to the sum of column
  ℓ¹ norms to the fourth power. Lean retains the finite integral of
  the absolute fourth Gaussian moment in the constant. The test in
  the theorem is the complement of the product bump, which gives the
  same absolute expectation difference. `profile_tail_truncation`
  is the uniform-in-time probability theorem with explicit parameters.
  `signBlockLaw` identifies the source measure for every injective finite
  coordinate selection under the infinite coin product. `linearBoxComparison`
  gives both hard-box probability inequalities for relative slack and a
  dimension-independent constant. `meshQuarticBudget` evaluates the sum
  bound for normalized columns. `withinGram_bound` and `crossGram_bound`
  prove the entrywise kernel estimates, including zero time and odd degree.
* For Directions 2 and 3 the Gaussian object is precisely the centered
  law with the kernel $K$ above, with product law for the two endpoints.
  The spectral input for the logarithmic statement is
  $\log F(r)\sim-2\log^3(1/r)/(3\pi^2)$. For the exact inverse
  statement also provide existence and stability of the inverse and
  the fixed-relative shrinkage bound in the dense-block argument.
  The probabilistic interface for the block assembly is the displayed
  two-sided single-degree inequality, uniformly for fixed slack and
  radii comparable in log to $L_n$. Its continuum mesh estimates,
  Gaussian smooth-test interpolation and assembly into that inequality still need Lean
  proofs. The fresh-block and dyadic Borel–Cantelli conclusions above
  are paper arguments. No theorem here assumes the conclusion of #524.
