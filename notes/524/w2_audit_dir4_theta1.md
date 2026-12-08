# Wave 2 Track A referee report on the elementary lower envelope

**PASS for the paper theorem.** The coefficients of $L^2\log L$ in the three log probabilities are $-2/\pi^2,-1/\pi^2,0$, in energy, full-noise supremum, and restricted-noise supremum order. The critical cancellation occurs at *original* Laplace time $s=L$. The estimates imply a strictly positive finite liminf in the elementary normalization, with deterministic lower and upper bounds. There is no computed limiting multiplier. The result improves the elementary-scale precision of Letwin–Sawhney v1, whose Theorem 1.1 already gives an exact liminf in an implicit normalization and whose Theorem 2.7 gives a larger error for $\log F$. The priority comparison here is with that preprint. [Letwin–Sawhney, Theorems 1.1 and 2.7](https://arxiv.org/html/2604.19294v1)

**Black-box verdict.** The correlation inequalities in the original proof apply. They can also all be removed. The replacement below counts the unit cubes intersecting a typical ellipsoid of the observations and takes the difference of two independent paths in the same cube. Its logarithmic cost beyond the half log determinant is $O(k)$ for $k$ observations, including in singular cases. The short-time Taylor coefficients and the long-time mesh go in *one* vector. Direction 1 supplies the degree transfer. Direction 2 supplies the local dilation needed if one also wants the implicit liminf to equal one. For the elementary constant-factor conclusion, a direct degree argument dispenses even with local dilation. The machine-checked pieces and remaining formal work are listed at the end.

For Lebesgue-almost every $t$ the conclusion under review is
$$
 0<c\ \le\ \liminf_{n\to\infty}
 \frac{M_n(t)}{\sqrt n\,\exp[-(3\pi^2/4)^{1/3}(\log\log n)^{1/3}]}
 \ \le\ C<\infty .
$$
Here $L=\log(1/\delta)$ throughout the small-ball estimates. Combined with the Salem–Zygmund upper envelope this answers the lower-envelope part of the order question on the real interval. [Wave 1 argument under review](dir4_sharp_lower_envelope.md) · [Erdős problem statement](https://www.erdosproblems.com/524)

## 1. Audit of both determinant estimates

Let $U(s)=\int_0^\infty e^{-sx}\,dB_x$, $W(t)=U(e^t)$, $t\ge0$, and $K_{ij}=1/(e^{t_i}+e^{t_j})$. The integral operator $T$ with this kernel is a Gram operator. Its feature map is Hilbert–Schmidt since $\int_0^\infty\!\int_0^\infty e^{-2e^t x}\,dx\,dt=1/2$. In particular its trace is $1/2$. Let $e^u$ be the covariance multiplier, $\phi(x)=-\log\tanh(|x|/2)$, $A=\pi^2/2$, and $J(v)=v^3/(12A)$.

* **Exact identity.** With $a_i=e^{t_i}$, the determinant is $\prod_i(2a_i)^{-1}\prod_{i<j}[(a_i-a_j)/(a_i+a_j)]^2$. This follows either from Cauchy's formula or from the successive pivots already in the repository. The absolute ratio is $\tanh(|t_i-t_j|/2)$. Scaling the whole matrix by $e^u$ adds $mu$ to its log determinant. Thus $E_u=\sum_i(u-t_i-\log2)-\sum_{i\ne j}\phi(t_i-t_j)$. Repeated locations give a zero minor and may be dropped when bounding its exponential from above. The empty minor is one. [Existing finite pivot proof](../../Erdos/Problem524/LaplaceGram.lean)
* **Regularization.** Off the diagonal, $\phi=2\sum_{k\text{ odd}>0}e^{-k|x|}/k$. Integrating termwise gives $4\sum_{k\text{ odd}>0}k^{-2}=A$. Truncation at $k\le\lceil u\rceil$ gives $0\le h\le\phi$, with the extended value $+\infty$ for $\phi(0)$. The odd harmonic sum gives $h(0)=\log u+O(1)$, and $0\le A-a=O(1/u)$ for $a=\int h$. The transform of $e^{-k|x|}$ is $2k/(k^2+\xi^2)$. Fourier inversion against a finite signed measure and its reflection proves positivity even for atoms. Expanding at $\nu-p\,dt$ gives the direction and factor two in (2), with the diagonal **added back** as $mh(0)$. Cauchy–Schwarz and Young give $\int p(h*p)\le a\|p\|_2^2$.
* **Left endpoint.** The full ramp $g(y)=(v-y)_+$ is convex, and $h/a$ is an even probability density with finite first moment. Its convolution with $g$ dominates $g$. For each exponential and each $t\ge0$, the removed contribution from $y<0$, in units $e^{-kt}$, is $v/k+1/k^2$. The replacement on $[-1,0)$, in the same units before the common normalization, contributes $(v+1)(1-e^{-k})/[k(1-e^{-1})]\ge(v+1)/k\ge v/k+1/k^2$. This comparison holds at $t=0$ itself. At $t=v$ and beyond the required lower bound is zero. Thus $2h*p\ge(v-t)_+$ everywhere on the half-line. The positive-side contribution to $a\int p^2$ is $v^3/(12a)$, the negative-side contribution is $O(v^2/a)$. Replacing $a$ by $A$ costs $O(u^2)$ for $v\asymp u$.
* **Discrete upper bound.** Set $v=u+h(0)-\log2$. The unabsorbed one-point term is at most $v-t-(v-t)_+\le0$, uniformly even for arbitrarily many points. Replacing $v$ by $u+\log u$ costs $O(u^2)$.
* **Integrated upper bound.** Set $d=h(0)-\log(2u)$, $b(t)=u\exp(-(t-u)_+/2)$, $v=u+2|d|+1$. After subtracting $\log b(t)$ the one-point term is $u-t+d$ for $t\le u$, and $d-(t-u)/2$ otherwise. On the second range it can be positive only for $t-u<2d$, where $v-t\ge d-(t-u)/2$. This proves the product majorant with **one** factor $\exp(J(u)+O(u^2))$ per configuration. The exponential generating series for the products gives $\exp(\int b)=\exp(u^2+2u)$. On a compact interval the continuous positive kernel has the Fredholm expansion. For projections $P_R$ onto $[0,R]$, $P_RT^{1/2}\to T^{1/2}$ in Hilbert–Schmidt norm, so the compressed operators converge in trace norm. Determinant continuity and monotone convergence of the nonnegative integrals give the half-line expansion.
* **Discrete lower bound.** On $[0,u]$, $q(t)=(u-t)/(2A)$. There are $m=\lfloor u^2/(4A)\rfloor$ full unit-mass cells. A leftover length $\ell$ has mass $\ell^2/(4A)<1$, so omitting it costs only $O(1)$ in $\int((u-t)q-Aq^2)=J(u)$. Sample independently with density $q$ in each full cell. The expected ordered interaction equals the full interaction of $q_D$ less the sum of the same-cell interactions. The former is at most $A\int q_D^2$, and each latter integral is at least $\log(2/d_i)$ since $\tanh(|t-s|/2)\le d_i/2$. The logarithmic singularity is integrable. Jensen on the lengths gives $-\sum\log d_i\ge m\log(m/\sum d_i)\ge m\log(m/u)=m\log u-O(m)$. The floor changes $J'(u)\log u$ by $O(\log u)$. Taylor's formula leaves $O(u\log^2u+\log^3u)=O(u^2)$. Selecting a realization at least as good as the mean proves $\sup E_u\ge J(u+\log u)-O(u^2)$.
* **Integrated lower bound.** Keep these cells and their permutations in degree $m$. They are disjoint up to endpoints and cancel the factorial. Changing from Lebesgue to sampling density and applying Jensen bounds the log integral below by $\mathbb E[E_u-\sum_i\log q(t_i)]$. Both endpoints of the affine density in a full cell are nonnegative and their average is $1/d_i$. Thus its maximum is at most $2/d_i$, even when the last right endpoint is $u$ and its density is zero. The logarithms are integrable since $q\log q$ extends continuously at zero. The cell logarithms cancel within $O(m)$.

In particular, with absolute remainders as $u\to\infty$,
$$
 \sup_S E_u(S)=J(u+\log u)+O(u^2),\qquad
 \log\det(I+e^u T)=J(u)+O(u^2).
$$ The uniformity in cardinality of the discrete upper bound is important when it is applied to every principal minor of a mesh.

## 2. Energy saddle, spatial variance and the boundary

Let $Q=\int W^2\,dt$, $H(\delta)=P(Q\le\delta^2)$, $s=\log r$. Diagonalizing the covariance gives $D(r)=\tfrac12\log\det(I+2rT)=s^3/(12\pi^2)+O(s^2)$. The saddle exists uniquely for $0<\delta^2<1/2$ because $D'(r)=\sum\lambda/(1+2r\lambda)$ decreases strictly and continuously from $1/2$ to zero. Layer cake gives
$$
 rD'(r)=\tfrac12\int_0^\infty N(z/(2r))(1+z)^{-2}\,dz\sim s^2/(4\pi^2).
$$
The cited counting law has exactly the normalization for this $T$. After division by $s^2$, the integrable majorant is a constant times $(1+\log_+^2(1/z))/(1+z)^2$. Alternatively the counting law can be removed: $s\mapsto D(e^s)$ is convex by its sum of log-sum-exponentials. Its derivative is between the two secants of width $\sqrt s$. Inserting the cubic estimate gives $s^2/(4\pi^2)+O(s^{3/2})$ for either secant. This uses convexity before taking differences. [Letwin–Sawhney, Proposition A.4](https://arxiv.org/html/2604.19294v1#A1)

At the saddle, $s-2L=2\log s-\log(4\pi^2)+o(1)$, hence first $s\sim2L$, then $s=2L+2\log L-\log(\pi^2)+o(1)$. Under the tilt $dP_r=e^{D-rQ}dP$, $Q$ is a sum of independent $b_jZ_j^2$, $b_j=\lambda_j/(1+2r\lambda_j)$. The variance is $2\sum b_j^2\asymp s^2/r^2$: $b_j\le1/(2r)$ gives the upper bound, and the $N(1/r)$ terms with $b_j\ge1/(3r)$ give the lower bound. The third absolute centered moment sum divided by variance to power $3/2$ is $O(1/s)$. The finite-sum Berry–Esseen estimate passes to the summable series by $L^2$ convergence. The tilted probability of the last standard deviation below the mean tends to $\Phi(0)-\Phi(-1)>0$. Undoing the tilt there loses $O(r\,\mathrm{sd})=O(L)$ from the Chernoff upper exponent. Expansion gives
$$
 \log H(e^{-L})=-2L^3/(3\pi^2)-(2/\pi^2)L^2\log L+O(L^2).
$$
If $D(e^s)-s^3/(12\pi^2)=b s^2+o(s^2)$, the residual coefficient is indeed $(1+\log\pi^2)/\pi^2-4b$. Existence of this limit is open in the argument. For just the displayed $O(L^2)$ theorem even Berry–Esseen and counting can be omitted: choose the tilt with mean $\delta^2/2$, use the convex secants above and Markov to get $H\ge e^{-D(r)}/2$. Its $s=2L+2\log L+O(1)$ suffices, paired with Chernoff at the original saddle.

Writing $k_t=T(\cdot,t)$, completing the Gaussian square gives
$V_r(t)=T(t,t)-2r\langle k_t,(I+2rT)^{-1}k_t\rangle$.
For example first tilt by finitely many KL coordinates, leaving their independent orthogonal complement untouched, then take the limit by dominated convergence on the density and Parseval on the correction. For $h\ge0$, $W(z+h)=e^{-(z+h)/2}X_{z+h}$ with stationary $X$. Translating the integration variable gives $Q_z\overset d=e^{-z}Q$, with unit Jacobian. On continuous paths the right derivative of $e^{-rQ_z}$ is $rW(z)^2e^{-rQ_z}$. Local fourth moments and mean-square continuity give uniform integrability and continuity in mean of this integrand. Differentiation at zero gives
$$
 r\,\mathbb E[W(0)^2 e^{-rQ}]=rD'(r)e^{-D(r)}.
$$
Consequently $V_r(0)=D'(r)$ for *every* $r>0$; it equals $\delta^2$ at the saddle. At the $\delta$ saddle the supremum probability at $C\delta$ is at most $2\Phi(C)-1$. At the larger saddle radius $R=\delta\sqrt{L/\log L}$ it is at most $2\Phi(\delta/R)-1=O(\sqrt{\log L/L})$ when tested at $\delta$. The energy calculation is independent of the proof of the envelope.

## 3. Audit of the full-noise supremum

Write $G(\delta)=P(\sup_{t\ge0}|W(t)|\le\delta)$ and $u=2L$. For the selected distinct points of §1, multiply the volume of the radius $\sqrt m\,\delta$ ball by the maximum Gaussian density. The result is
$$
 \frac{(m/2)^{m/2}}{\Gamma(1+m/2)}
       \frac{\delta^m}{\sqrt{\det K_S}}
 =\frac{e^{m/2}}{\sqrt{\pi m}}(1+O(m^{-1}))e^{-E_u(S)/2}.
$$
There is no $m\log m$ term. In fact integrating over the mesh *cube* directly gives the shorter upper bound $(2/\sqrt{2\pi})^m e^{-E_u(S)/2}$. Here $m=\lfloor u^2/(4A)\rfloor$. The optional early-energy comparison in the source also works: on the early box the energy up to $2L$ is at most $2L\delta^2$, and the mean remaining energy is $\delta^2/2$. Markov and Gaussian correlation justify the stated factor two. The determinant upper bound already suffices.

For the original lower bound the tilted covariance has eigenvalues $\lambda/(1+\lambda/\eta^2)\le\eta^2$, also for zero eigenvalues. The normalizer is $\det(I+K/\eta^2)^{-1/2}$; when returning to the original law the remaining exponential factor is at least one. Applying Šidák to the centered tilted coordinates costs at most $O(k)$ in the log. Principal-minor expansion has exactly $2^k$ indexed terms including the empty one. Each nonzero term is covered by §1 at $u'=-2\log\eta=u+O(1)$ for $\eta\asymp\delta$. With $k=O(L^2)$ both costs fit.

For the analytic interpolation let $c=j+1/2$, $j\ge0$. On $|z-c|=1$,
$$
 \Re(e^z)=e^{\Re z}\cos(\Im z)\ge e^{c-1}\cos 1>0.
$$
Hence the $L^2(dx)$ norm of the analytic feature is at most $C e^{-c/2}$. Differentiation under the integral on smaller neighborhoods follows by exponential domination; the circle lies strictly inside the strip $|\Im z|<\pi/2$. The normalized stationary covariance as a function of the difference has its first poles at $\pm i\pi$. Hilbert-valued Cauchy bounds every Taylor coefficient by $Ce^{-c/2}$ in norm, so the Gaussian coefficients have that bound in first absolute moment as well. Absolute summation on the half-radius interval gives the continuous version (equality on rationals), expected remainder $O(e^{-c/2}2^{-d})$, and expected full supremum $O(e^{-c/2})$ there. These bounds also hold for restrictions of the feature in $x$.

On $[0,b]$, $b=\lceil2L\rceil$, $d=\lceil2L/\log2\rceil$, even the weaker $O(b2^{-d})=o(\delta)$ controls the joint remainder by Markov. A unit interval parametrized by $c+\frac12\cos\theta$ gives an even trigonometric polynomial $P$ of degree at most $d$ whose full periodic norm is the norm on $[0,\pi]$. The Bernstein bound $\|P'\|\le d\|P\|$ and angle gap at most $1/(2d)$ give $\|P\|\le2\max_{\rm mesh}|P|$, with $O(bd)$ evaluations. If desired, the same count follows directly from Cauchy's formula: the polynomial $w^d P(\theta)$, $w=e^{i\theta}$, has degree at most $2d$; the maximum principle inside the unit circle and the reversed polynomial outside give $|P(\theta+iy)|\le e^{d|y|}\|P\|$. Cauchy at radius $1/d$ gives $ed\|P\|$, so reduce the gap by the constant $e$. Mesh values at most $\delta/4$ and remainder at most $\delta/8$ give full norm at most $7\delta/8$. On the infinite tail stationarity gives a full-box probability $G(e^{b/2}\delta)\ge G(1)>0$ (positivity also follows from the independent-copy proof below). The three events in the source are symmetric convex for the joint Gaussian observables. Approximate each supremum by increasing finite sets of rational evaluations and take decreasing event limits. Royen's inequality thus applies to their intersection. The resulting matching bounds are
$$
 \log G(e^{-L})=-\tfrac12 J(2L+\log(2L))+O(L^2)
 =-2L^3/(3\pi^2)-L^2\log L/\pi^2+O(L^2).
$$

## 4. Audit of the cutoff and cancellation

Write $Y(s)=\int_0^1 e^{-sx}dB_x$, $F(\delta)=P(\|Y\|_{[0,\infty)}\le\delta)$. Splitting the *same* white noise at 1 gives $U(s)=Y(s)+e^{-s}U'(s)$ for $s>0$, with $U'$ independent of $Y$. The identity holds simultaneously by continuity. For $v,w\ge1$, the covariance of $U(Lv),U(Lw)$ is $1/[L(v+w)]$. Equivalently $y=Lx$ contributes $L^{-1/2}$ in the Brownian integral. Thus the long-time box for $U$ has exactly probability $G(\sqrt L\,\delta)$. The $Y$-box together with the independent event $\sup_{s\ge L}|U'(s)|\le1$ implies the $2\delta$-box for $U$ since $e^{-L}=\delta$. This proves the stated upper bound divided by $G(1)$.

In the opposite direction Anderson applies on every finite long-time mesh by conditioning on the independent added noise and integrating the translated-box bound. Take a dense limit. In the short chart $B_j=\int_0^1 x^j dB_x$ has variance $1/(2j+1)$. The exponential series agrees in mean square with $Y(s)$, and expected absolute summability on compact intervals gives the path identity. For $d_0=\lceil e^2 L\rceil$ the expected uniform tail is at most $\sum_{j>d_0}(eL/j)^j\le\sum_{j>d_0}e^{-j}=o(\delta)$. The first terms sum to at most $(\delta e^{-L}/2)e^L=\delta/2$ on the prescribed coefficient box. Its Šidák product costs $O((d_0+1)(2L+1))=O(L^2)$. Markov on the series remainder and Royen on the joint symmetric convex constraints complete the original lower bound in (3). If the absolute-coefficient tail is used instead of the path remainder, finite partial sums of absolute values are convex as well.

At radius $r=\sqrt L e^{-L}$, $u=-2\log r=2L-\log L$ and
$$
 u+\log u=2L+\log(2-\log L/L)=2L+\log2+o(1).
$$
In particular the correction lies in $[0,\log 2]$ for $L\ge1$. The upper comparison uses $2r$, shifting the argument by only $O(1)$. Since $J'(v)=v^2/(4A)$, (3) yields $\log F(e^{-L})=-2L^3/(3\pi^2)+O(L^2)$. The difference from $\log H$ is $+(2/\pi^2)L^2\log L+O(L^2)$.

## Removing Šidák, Royen and Anderson at quadratic precision

**Independent-copy lemma.** Let $Z$ be a $k$-vector of centered Gaussian linear observables on a Gaussian path $X$, already divided by their desired mesh or coefficient widths. Write $K=\operatorname{Cov}Z$ and $A_0=(I+K)^{1/2}$. Let $\mathcal B$ be a measurable good event on the same path of probability at least $3/4$. Its conditions may depend arbitrarily on $Z$. Use half-open unit grid cubes in the *observation coordinates*. The following estimates hold for $k\ge1$.

1. $\mathbb E\|A_0^{-1}Z\|_2^2=\sum_i\lambda_i/(1+\lambda_i)\le k$. The ellipsoid $E=A_0 B_2(2\sqrt k)$ has mass at least $3/4$ by Markov. Thus $\mathcal B\cap\{Z\in E\}$ has mass at least $1/2$.
2. Every grid cube meeting $E$ is contained in $A_0 B_2(3\sqrt k)$. Indeed two points of a unit cube are at distance at most $\sqrt k$, and $\|A_0^{-1}\|_{\rm op}\le1$. By disjoint volume, their number $N$ is at most
   $$
   \det(A_0)\operatorname{vol} B_2(3\sqrt k)
       \le (3\sqrt{2\pi e})^k\sqrt{\det(I+K)} .
   $$
   The volume bound follows by integrating the standard Gaussian on $B_2(\sqrt k)$, where its density is at least $(2\pi e)^{-k/2}$. The regularizing identity matrix handles zero eigenvalues.
3. Take two independent copies $X_1,X_2$. Write $p_i$ for the mass of the good event in $E$ and cube $i$. Both copies are good and in the same cube with probability $\sum_i p_i^2\ge(\sum_i p_i)^2/N\ge1/(4N)$. The process $X_*=(X_1-X_2)/\sqrt2$ has the original law, by orthogonal rotation of independent centered Gaussian inputs. On that event $\|Z_*\|_\infty\le1/\sqrt2$. Any linear remainder or tail bounded in norm by $h$ on each good copy is bounded by $\sqrt2 h$ on $X_*$. This gives the needed joint lower bound. The square applies to a mass at least $1/2$; the large determinant occurs **only once**, through $N$.

This uses spectral coordinates for the typical ellipsoid and observation coordinates for the cubes. Forcing an independent eigenvector-coordinate box into a fixed-radius Euclidean ball can cost an extra $k\log k/2$ from the unit ball volume. That is an avoidable loss of that particular sufficient event. The radius $O(\sqrt k)$ in the volume calculation above cancels it. Exact factorization of independent *input* blocks alone does not justify factorizing long- and short-time events. [Existing spectral synthesis and box/tail factorization](../../Erdos/Problem524/IndependentModeLower.lean)

**Application to $G$.** Use radius $r=e^{-l}$ with $l$ large, and the mesh from §3 on $[0,b]$, now with $b=\lceil 2l+h\rceil$. Here $h\ge0$ is an absolute padding chosen to make the expected tail supremum at most $r/64$: the sum over unit intervals from $b$ on is at most $C e^{-b/2}$ by the coefficient estimate in §3, so it suffices that $C e^{-h/2}\le1/64$. Use $d=\lceil2l/\log2\rceil$. As the joint expected remainder is $o(r)$, it is at most $r/128$ eventually. On a single path require tail norm at most $r/4$ and all retained-interval remainders at most $r/16$. Markov and a union bound cost at most $1/16+1/8<1/4$ in probability. Take $Z$ to be the mesh values divided by $r/4$. Its regularized determinant satisfies
$$
 \log\det(I+K)\le J(u+\log u)+O(l^2),\qquad u=2l.
$$
Indeed the largest minor of the scaled mesh covariance is controlled by (1) at $u+\log16$, and summing costs $k\log2=O(l^2)$. On a same-cube hit the mesh norm on the difference path is at most $r/(4\sqrt2)$, each remainder is at most $\sqrt2 r/16$, and the tail norm is at most $\sqrt2 r/4$. The interpolation inequality gives $2(r/(4\sqrt2)+\sqrt2 r/16)+\sqrt2 r/16<r$. The lemma proves $\log G(r)\ge-J(u+\log u)/2-O(l^2)$. It also proves positivity at every larger radius, including 1. This argument only needs Markov on ordinary, untilted paths.

**Application to $F$.** Use the long chart $V(t)=\sqrt L\,Y(Le^t)$, $t\ge0$, at radius $r=\sqrt L\,\delta$, $l=-\log r$. After rescaling white noise its features are the full features of $W$ restricted to $x\in[0,L]$. This proves two facts independently. Its complex Taylor bounds, including the tail estimate, hold with the same constants, and on every mesh $\operatorname{Cov}(V)\preceq\operatorname{Cov}(W)$ by the Gram integral over the omitted interval. No Gaussian measure comparison follows or is needed here.

On the *same original path*, augment the long mesh divided by $r/4$ with $B_0,\ldots,B_{d_0}$ divided by $a_0=\delta e^{-L}/2$. Use the good event for the long chart above and also require the short Taylor remainder at most $\delta/4$. The latter failure is $o(1)$ by §4, so the whole event still has probability at least $3/4$ eventually. On a same-cube hit the long norm on the rotated path is at most $r$. Its short polynomial is bounded by $a_0 e^L/\sqrt2$, and its short remainder by $\sqrt2\delta/4$, with sum less than $\delta$. Both charts therefore satisfy the *original* $F$ constraints on this one rotated path.

Write $K$ for the covariance of this joint normalized vector. Take the Schur complement in the positive definite matrix $I+K$ at the long block. The complement is bounded above by the regularized short block; Hadamard bounds its determinant by the product of the latter's diagonal entries. Positive-definite determinant monotonicity follows by conjugating with the smaller matrix's inverse square root. Hence
$$
 \det(I+K)\le
 \det\big(I+16\operatorname{Cov}(W_{\rm mesh})/r^2\big)
       (1+a_0^{-2})^{d_0+1}.
$$
The added log cost is $(d_0+1)\log(1+4e^{4L})=O(L^2)$. The dimension of the joint vector is $O(l^2+L)=O(L^2)$. The independent-copy lemma gives
$$
 \log F(\delta)\ge-\tfrac12 J(2l+\log(2l))-O(L^2).
$$
The proved upper bound on $G(r)$ gives the lower side of (3) with $e^{-O(L^2)}G(r)$, and the independent-increments upper side of (3) is unchanged. This proves the sharp cancellation with all three Gaussian comparison inequalities eliminated. The finite vector lemma, Gram and determinant comparisons suffice for the rare-event cost. Analytic control of the continuum and almost-sure degree arguments still have to be supplied, even in a finite-dimensional approach. One can use finite jointly Gaussian lists of all tested features, including Taylor coefficients, and exhaust countable lists by monotone limits; the bounds on sums of expected absolute coefficients are uniform in truncation. No continuum Gaussian correlation theorem enters this passage.

## 5. Inversion and replacement of Letwin–Sawhney Theorem 1.1

Put $a=2/(3\pi^2)$, $x_n=(\log\log n/(2a))^{1/3}$, $b_n=F^{-1}((\log n)^{-1/2})$. At $L=-\log b_n$, $|a(L^3-x_n^3)|\le K L^2$. The positive factor $L^2+Lx_n+x_n^2\ge L^2$ gives $|L-x_n|\le K/a$. Multiplying the inverse-normalized liminf one by the eventual lower and upper bounds on $b_ne^{x_n}$ gives the claimed positive finite bounds. Adding a single independent constant sign changes every norm by at most one, while $\sqrt n e^{-x_n}\to\infty$; passing to its marginal gives the one-indexed statement. The cylinder masses $2^{-m}$ give the same conclusion for almost every binary expansion. More generally a term $cL^2\log L+dL^2+o(L^2)$ in $\log F+aL^3$ yields $L/x_n\to1$, then $L-x_n=O(\log x_n)$ by the same factorization, then $L-x_n=(c\log x_n+d)/(3a)+o(1)$. Replacing the normalized quadratic factor by 3 costs $O((\log x_n)^2/x_n)$. Thus the power of $\log\log n$ is $-c/(9a)$, here zero. A specific multiplicative constant would require more information. [Existing inversion lemmas](../../Erdos/Problem524/SharpInversion.lean)

**Yes for the inverse-normalized transfer.** Direction 1's *full paper comparison*, including its continuum approximation and Gaussian Gram interpolation, supplies for fixed relative slack $0<\rho<1$
$$
 F((1-\rho)r)^2-e_n\le P(M_n/\sqrt n\le r)
 \le F((1+\rho)r)^2+e_n,\qquad e_n=n^{-1+o(1)}.
$$
The square comes from two independent Gaussian target endpoints. The actual polynomial endpoints share signs. The error is absolute and uniform at the needed radii on a dyadic block. The finite smooth-test lemma alone would not provide this statement. Direction 1 also proves the increment control by two walk maxima. Direction 2's (7) holds for the same $F$. On its sample span the squared projection on the box is $o(1)$ uniformly in the larger list, by the sampled Gram inverse bound. On each perpendicular direction the conditional second moment is at most one by the even decreasing slice weight. Differentiation in the linear Gaussian coordinates therefore gives at least $k-o(1)$ for the derivative of log mass in log radius, $k\asymp L^2$. Integrating before the dense-list limit gives (7). Its marginal log-concavity argument uses ordinary one-dimensional transport. It also yields continuity and strict increase as explained in Direction 2. The nondegenerate zero-time marginal gives the limit zero at radius zero. [Direction 1](dir1_lindeberg_foundation.md) · [Direction 2, local dilation](dir2_gci_free_smallball.md)

Here are the two summability checks. Write $s_n=(\log\log n)^{1/3}$ and $C_*=(3\pi^2/4)^{1/3}$. Fix a tolerance $0<\eta<1$.

* For eventual exclusion below $(1-\eta)b_n$, use degrees $N=2^k$ and relative degree mesh $\Delta=e^{-A_1s_N}$ with $A_1>2C_*$, so the walk increment bound $O(\sqrt{\Delta N(\log(1/\Delta)+\log\log N)})$ is $o(\sqrt N b_N)$ outside a summable $O(k^{-2})$ exception. This estimate follows by covering with windows of length $2\lceil\Delta N\rceil$ and applying the exponential walk maximum bound to the ordinary and alternating signs. Rounding gaps costs at most one degree. From (7) changing $\log F(b_N)$ by $o(s_N^2)$ changes $\log b_N$ by $o(1)$, first bracketing by the unit log-radius interval. This applies across the dyadic block. Reserve fixed slack for normalization, increments and the single-degree comparison. For any remaining fixed shrink, (7) bounds its squared probability by $(\log N)^{-1}e^{-c_\eta s_N^2}$ (a smaller shrink within the unit window suffices). Summing over the mesh costs $O(e^{A_1s_N})$. The block series converges by substituting $y=\log k$ into the integral of $k^{-1}\exp(O((\log k)^{1/3})-c(\log k)^{2/3})$. The additive comparison errors are summable as well.
* For frequent hits below $(1+\eta)b_n$, take $N_j=\lceil\exp(A_1 j(\log(j+1))^{1/3})\rceil$. The fresh block has length $m=N_{j+1}-N_j\sim N_{j+1}$. Factor $x^{N_j}$ out of $\sum_{i=1}^m \xi_{N_j+i}x^{N_j+i}$ and apply the comparison directly at degree $m$. The shifted norm is bounded by the unshifted norm. The old norm is eventually $O(\sqrt{N_j\log j})$ by the same two walk maxima and summable exceptions. Relative to $\sqrt{N_{j+1}}b_{N_{j+1}}$ it is $o(1)$ since $\log(N_{j+1}/N_j)\sim A_1(\log j)^{1/3}$. Inverse stability gives $b_m/b_{N_{j+1}}\to1$. A fresh hit below $(1+\eta/2)b_m$ has probability at least $1/\log m-e_m$ by choosing $\rho$ small enough. The sum diverges as $\sum 1/[j(\log j)^{1/3}]$, and the unshifted fresh hits are independent. The two Borel–Cantelli lemmas and a countable sequence $\eta\downarrow0$ give the implicit normalized liminf one.

This replaces the invocation of Theorem 1.1 for the paper result, including its continuity and inverse-stability inputs. No simultaneous coupling across degrees is required.

**Shorter transfer for the elementary target.** Even Direction 2's local slope can be bypassed here. Let $q_n=e^{-x_n}$. If $|\log F(e^{-L})+aL^3|\le K L^2$, then for fixed $B>K/(3a)$ expanding at $x_n\pm B$ gives, for some $\gamma>0$ eventually,
$$
 F(e^{-B}q_n)^2\le(\log n)^{-1}e^{-\gamma x_n^2},
 \qquad F(e^{B}q_n)^2\ge(\log n)^{-1}e^{\gamma x_n^2}.
$$
The strict inequality on $B$ makes the leading quadratic gain dominate the unknown error on either side. Take the eventual-exclusion multiplier small enough that, after mesh and comparison slack, its radius is at most $e^{-B}q_n$. Take the fresh-hit multiplier large enough that its shrunk radius is at least $e^B q_m$. The same convergent and divergent series above apply, with $q_m/q_{N_{j+1}}\to1$ and dyadic stability now explicit from $x_n$. This proves the elementary two-sided liminf directly with no inverse theorem, ordinary marginal log-concavity, (B)-inequality or KMT. Subtraction of $O(L^2)$ remainders at *arbitrarily close* fixed multipliers would not justify the inverse-normalized liminf one. The direct proof uses widely enough separated fixed multipliers.

## Numerical audit and correction

The spectrum routine uses Gauss–Legendre weights on $[0,T_0]$ with Jacobian $T_0/2$ and the two square-root weights in the Gram matrix. The threshold $m\,\mathrm{eps}\,\lambda_1$ discards unresolved eigenvalues. Bisection solves the strictly decreasing retained mean equation in $\log r$. These are finite-rank, finite-precision calculations; a roundoff threshold is not a certified continuum error. The contour integrand uses bands $2r\lambda/(1+2r\lambda)$ and center $r\delta^2$. The denominator $1+it$, its phase $-\arctan t$, and the one-sided prefactor $1/\pi$ agree with CDF inversion. For $p$ active bands at the integration endpoint $T$, bounding their moduli by $(t\,\mathrm{band})^{-1/2}$ and the denominator by $1/t$ yields the stated $2/(\pi p)$ tail bound times the endpoint product. QUADPACK's local error is an estimate.

In path mode the pivot column has magnitude given by residual product times $e^{-t/2}\operatorname{sech}((t-p)/2)/\sqrt2$ with the sign of the residual product. A global sign per column is immaterial. The residual product update by $\tanh((t-p)/2)$ is the rank-one Cauchy identity. The quadrature-row SVD shrinks *all* right singular directions by $(1+2r\lambda)^{-1/2}$, retaining unit variance for null modes. Reweighting only samples with $Q\le\delta^2$ by $\exp(r(Q-\delta^2))$ estimates $H/e^{r\delta^2-D}$. The reported log standard error is a delta-method sampling error. The grid-hit counts refer to the tilted grid law. The displayed endpoint variance of one is exact for the continuum energy tilt only. Finite interval, quadrature, rank and observation-grid errors remain, and the script does not sample the rare $F$ event.

**Fix required in the probe, independent of the theorem.** Its original JSON field named `H_quadratic` used the saddle bound $S$ in place of $\log H$. The memo's table used the correct contour residual. The script now emits the old value under `saddle_quadratic` and the contour residual under `H_quadratic` (null without contour inversion). Decimal spectrum inputs for radii in log units and interval endpoints now reach mpmath without an intermediate binary64 rounding. JSON scalar summaries and the contour integration still use machine precision. [Corrected probe](../../scripts/524/sharp_smallball_probe.py)

For a reproduction check on this worktree use the following commands.

~~~sh
probe=scripts/524/sharp_smallball_probe.py
uv run "$probe" spectrum --L 2 --end 30 --nodes 36 --digits 45 --cdf-atol 1e-9
uv run "$probe" paths --L 2 --end 30 --nodes 36 --grid 601 --samples 4000 --batch 250 --seed 525 --C 0.5 1 2
~~~

The first gives $s=4.4304946045$, $S=-2.5488200028$, contour $\log H=-3.6580498471$, and respective quadratic residuals $-0.36164910$ and $-0.63895656$. The second gives boundary variance ratio $1.00000014$, $\log H=-3.63550$ with estimated standard error $0.01455$, and 2541 of 4000 tilted grid hits at $C=1$. This is a check on the implementation, with no inference about an asymptotic fourth coefficient.

**Independent determinant test.** At 100 decimal digits, take $m=\lfloor u^2/(4A)\rfloor$ and midpoint-in-mass nodes $t_i=u-\sqrt{u^2-4A(i+1/2)}$ for $0\le i<m$. Evaluate the dense matrix determinant by mpmath LU, independently sum the log diagonal and twice the unordered log-tanh interactions, then compare. These deterministic nodes serve only as test configurations.

| $u$ | $m$ | Dense $E_u$ | Absolute difference from pair sum | $(E_u-J(u+\log u))/u^2$ |
|---:|---:|---:|---:|---:|
| 9 | 4 | 19.0557862458647 | 0 at working precision | −0.057425 |
| 17 | 14 | 115.690075110296 | $9.2\,10^{-99}$ or less | −0.055547 |
| 25 | 31 | 347.999712833217 | $4.6\,10^{-95}$ or less | −0.050339 |

## Lean verdict and route

**Target the constant-factor theorem directly**, with the log-scale result available as a corollary. The stronger target now has an argument using only the *discrete* half of (1), the independent-copy lemma, the two path charts and the direct two-multiplier degree transfer. Fredholm integration, eigenvalue counting, tilted endpoint variance, the energy saddle and inverse dilation can all be left off this dependency chain. The existing finite-Gaussian interface gives cubic leading precision and does not imply a quadratic error. Its finite-$n$ law and the continuous $F$ used here need an explicit transfer if that interface is reused. [Current interface](../../Erdos/Problem524/SmallBallInterface.lean)

1. Starting with the finite Cauchy pivots, prove the discrete upper energy bound and the unit-mass-cell lower witness with the diagonal logarithm. Keep the error uniform in the minor used by the upper bound.
2. Combine the regularized ellipsoid volume count, the same-cell probability lemma, and Gaussian rotation. Formalize joint path observables as images of a common Gaussian input, including PSD and singular Grams. Add the Schur-complement estimate for the mixed short/long vector.
3. Prove the two uniform Taylor/mesh/tail estimates, assemble the two bounds for $F$ with quadratic remainder, and feed fixed radii to Direction 1's comparison. Finish its grid and covariance interpolation interface, then the walk-window and independent-block Borel–Cantelli arguments and the binary-digit pushforward. The logarithmic theorem can serve as a checkpoint if this shared degree infrastructure lands first.

The new module verifies the scaled log-Cauchy determinant with twice the unordered pair sum in `cauchy_log_energy`, `same_cell_product_lower` for arbitrary finite disjoint measurable good cells under an actual product measure, and `moving_cutoff_log_bounds` for every real $L\ge1$. The full Problem524 target built with the new import. Targeted `#print axioms` for all three declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The ellipsoid volume count, path arguments, determinant asymptotics and final almost-sure theorem above are paper proofs. [New Lean module](../../Erdos/Problem524/ThetaOneAudit.lean)
