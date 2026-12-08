# Direction 4. A constant-factor lower envelope via Cauchy determinants

Let $L=\log(1/\delta)$. With the normalizations of Letwin and Sawhney, the estimates obtained here are
$$
\begin{aligned}
\log H(e^{-L})&=-\frac{2L^3}{3\pi^2}-\frac{2}{\pi^2}L^2\log L+O(L^2),\\
\log G(e^{-L})&=-\frac{2L^3}{3\pi^2}-\frac{1}{\pi^2}L^2\log L+O(L^2),\\
\log F(e^{-L})&=-\frac{2L^3}{3\pi^2}+O(L^2).
\end{aligned}
$$
Here $H,G$ are respectively the weighted energy and supremum probabilities of the stationary comparison process. $F$ uses Brownian noise restricted to $[0,1]$. The second comparison, from $G$ to $F$, matters just as much as the passage from energy to supremum. In particular the power of $\log\log n$ multiplying the elementary lower envelope is **zero**.

The argument below is a research proof. The probabilistic transfer to Littlewood polynomials uses Theorem 1.1 of Letwin and Sawhney. The Lean check covers the deterministic inversion used in that transfer. The spectral argument uses the leading counting law and proves the required determinant remainder directly. [Letwin–Sawhney, Theorem 1.1 and Appendix A](https://arxiv.org/html/2604.19294v1)

## 1. The determinant of a set of evaluations

Write $Y(s)=\int_0^1 e^{-sx}\,dB_x$, $U(s)=\int_0^\infty e^{-sx}\,dB_x$ for $s>0$, and $W(t)=U(e^t)=e^{-t/2}X_t$. Write $T$ for the covariance operator of $W$ on $L^2(0,\infty;dt)$, the operator for the unit exponential weight called $H_1$ in the probe request. Then
$$
 T(t,s)=\frac{1}{e^t+e^s},\qquad Q=\int_0^\infty W(t)^2dt,\quad
 H(\delta)=P(Q\le\delta^2),\quad G(\delta)=P(\|W\|_{\infty,[0,\infty)}\le\delta).
$$
The trace is $1/2$. For a configuration $S=(t_i)_{i=1}^m$ of distinct points of the positive half-line, including its endpoint, let $K_S=(T(t_i,t_j))$. Cauchy's determinant identity gives exactly
$$
 E_u(S):=\log\det(e^u K_S)
 =\sum_i(u-t_i-\log 2)-\sum_{i\ne j}\phi(t_i-t_j),\quad
 \phi(x)=-\log\tanh(|x|/2).
$$
The sum counts ordered pairs. Define
$$
 A=\int_{\mathbb R}\phi(x)dx=4\sum_{k\ge1,\ k\ {\rm odd}}k^{-2}=\pi^2/2,
 \qquad J(v)=\frac{v^3}{12A}=\frac{v^3}{6\pi^2}.
$$
We will use two estimates with absolute remainder constants as $u\to\infty$:
$$
 \sup_S E_u(S)=J(u+\log u)+O(u^2),\qquad
 \log\det(I+e^u T)=J(u)+O(u^2).                                      \tag{1}
$$
Gao, Li and Wellner used sampled determinants for an earlier small-ball bound. Here the optimization over configurations and the control of the integrated minors retain the logarithmic correction. [Gao–Li–Wellner, section 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC3093923/)

The log shift in the first formula is the diagonal correction for the logarithmic singularity. In the second formula integration over the point positions cancels it.

### Upper bounds in (1)

Truncate $\phi$ to $h(x)=2\sum_{1\le k\le\lceil u\rceil,\ k\ {\rm odd}}e^{-k|x|}/k$, using the series for $\log((1+z)/(1-z))$. Thus $0\le h\le\phi$, $h(0)=\log u+O(1)$, and $a=\int h=A+O(1/u)$. Every summand has nonnegative Fourier transform. For $\nu=\sum_i\delta_{t_i}$ and any compactly supported bounded density $p\ge0$, positivity on $\nu-p\,dt$ gives
$$
 -\sum_{i\ne j}\phi(t_i-t_j)
 \le m h(0)-2\sum_i(h*p)(t_i)+\int p(h*p).
                                                                    \tag{2}
$$
The last integral is at most $a\int p^2$ by Young's inequality.

For $v\asymp u$, take $p=(v-t)_+/(2a)$ for $t\ge0$, and set $p=(v+1)/(2a(1-e^{-1}))$ on $[-1,0)$, zero further left. Then
$$
 2(h*p)(t)\ge(v-t)_+\quad(t\ge0),\qquad
 a\int p^2= v^3/(12a)+O(u^2)=J(v)+O(u^2).
$$
Indeed the uncut ramp on the whole line has convolution at least $a$ times its value by Jensen and evenness. For each exponential in $h$, the contribution lost on the negative axis, with the common factor $e^{-kt}/(2a)$ removed, is $v/k+1/k^2$. The added interval contributes $(v+1)(1-e^{-k})/[k(1-e^{-1})]$, which dominates it. This boundary estimate avoids extending the ramp a distance of order $\log u$.

In (2) take $v=u+h(0)-\log 2=u+\log u+O(1)$. Every one-point term is absorbed by the convolution bound. This proves the discrete upper bound, uniformly over the number and positions of points.

For the integral bound use $b(t)=u\exp(-(t-u)_+/2)$ on the half-line. Its mass is $u^2+2u$. Choose $v=u+O(1)$ so that
$$
 u-t-\log 2+h(0)-\log b(t)\le(v-t)_+ .
$$
Indeed the left side is $u-t+d$ up to $u$, then $d-(t-u)/2$, with $d=h(0)-\log(2u)=O(1)$. Taking $v=u+2|d|+1$ suffices. Inequality (2) and the convolution bound yield
$$
 \exp E_u(S)\le \exp(J(u)+O(u^2))\prod_i b(t_i).
$$
Integrate in the Fredholm expansion $\det(I+e^u T)=\sum_{m\ge0}(m!)^{-1}\int\exp E_u\,dt_1\cdots dt_m$. Summing the products costs $\exp(\int b)$, which is within the remainder. The expansion follows first on compact intervals for the continuous positive kernel, then by monotone convergence of the nonnegative minors. The compact compressions converge in trace norm by factoring $T$ through its Hilbert–Schmidt square root.

### Lower bounds in (1)

Put $q(t)=(u-t)_+/(2A)$ on $t\ge0$. Partition from zero into consecutive cells of unit $q$-mass, stopping before the final fractional cell, and call their union $D$. Their number is $m=\lfloor u^2/(4A)\rfloor$. The remaining part of $[0,u]$ has length at most $2\sqrt A$. Choose one independent point in each full cell with density $q$ there. Denote its cell length by $d_i$, and write $q_D=1_D q$. The expected ordered interaction is
$$
 \int q_D(\phi*q_D)-
 \sum_i\iint_{D_i^2}\phi(t-s)q(t)q(s)\,dt\,ds .
$$
The first term is at most $A\int q_D^2$. Each subtracted term is at least $\log(2/d_i)$, since $\tanh z\le z$. Also
$$
 \int_D ((u-t)q-Aq^2)=J(u)+O(1).
$$
Thus $\mathbb E E_u\ge J(u)+\sum_i\log(1/d_i)-O(m+1)$. By concavity of the logarithm and $\sum_i d_i\le u$, the sum is at least $m\log(m/u)=m\log u-O(m)$. A configuration attaining at least the expectation gives the first lower bound since $J'(u)=u^2/(4A)$.

For the Fredholm expansion keep just the term of degree $m$ and the regions with one point per cell. Their permutations cancel $m!$. Jensen gives the lower bound on its logarithm $\mathbb E[E_u-\sum_i\log q(t_i)]$. Since $q$ is affine on each cell with mean $1/d_i$, its maximum is at most $2/d_i$. This cancels the cell logarithms up to $O(m)$, proving the integral lower bound. All cell integrals of the logarithmic singularity are finite.

## 2. The energy saddle and tilted variance

Let $D(r)=-\log\mathbb E e^{-rQ}=\frac12\log\det(I+2rT)$ and $s=\log r$. Equation (1) proves $D(r)=s^3/(12\pi^2)+O(s^2)$. Appendix A of Letwin–Sawhney gives $N(y)\sim\log^2(1/y)/(2\pi^2)$ for the eigenvalue counting function. At the saddle $D'(r)=\delta^2$, which is unique for $0<\delta^2<1/2$, this gives
$$
 rD'(r)=\tfrac12\int_0^\infty \frac{N(z/(2r))}{(1+z)^2}\,dz
 \sim \frac{s^2}{4\pi^2},\qquad
 s=2L+2\log L-\log(\pi^2)+o(1).
$$
Dominated convergence after division by $s^2$ follows from $N(y)\ll 1+\log_+^2(1/y)$ and integrability against the displayed weight. This derives the saddle without differentiating an asymptotic remainder.

Under the tilt $dP_r=e^{D(r)-rQ}dP$, $Q=\sum_j b_j Z_j^2$ in law for independent standard normals and $b_j=\lambda_j/(1+2r\lambda_j)$. Its variance is $2\sum b_j^2\asymp s^2/r^2$. For the upper bound use $b_j\le 1/(2r)$ and the mean. For the lower bound use the $N(1/r)\asymp s^2$ terms with $b_j\ge1/(3r)$. The Lyapunov ratio of order three is $O(\max b_j/(\sum b_j^2)^{1/2})=O(1/s)$. The triangular-array central limit theorem applies by the summable third-moment Berry–Esseen bound and passage from finite sums. Therefore $Q\in[\delta^2-\operatorname{sd}_r Q,\delta^2]$ with probability bounded below. Undoing the tilt on this event, and using Chernoff in the other direction, yields
$$
 \log H(\delta)=r\delta^2-D(r)+O(L)
 =-2L^3/(3\pi^2)-(2/\pi^2)L^2\log L+O(L^2).
$$
If $D(r)=s^3/(12\pi^2)+b s^2+o(s^2)$, the coefficient of $L^2$ in $\log H$ is $(1+\log\pi^2)/\pi^2-4b$. Estimate (1) proves boundedness of the normalized spectral residual. It leaves existence and value of its limit $b$ open.

The **exact** tilted spatial variance is the diagonal of $T(I+2rT)^{-1}$, equivalently
$$
 V_r(t)=T(t,t)-2r\langle T(\cdot,t),(I+2rT)^{-1}T(\cdot,t)\rangle .
$$
This follows by Gaussian conditioning or the eigenfunction expansion, including the continuous evaluation variables. At the boundary there is a more informative identity,
$$
 V_r(0)=D'(r)=\delta^2 \quad\text{at the saddle}.
$$
Indeed $Q_z=\int_z^\infty W(t)^2dt\overset{d}=e^{-z}Q$ by stationarity of $X$. Differentiating $\mathbb E\exp(-rQ_z)=\exp(-D(re^{-z}))$ from the right at zero gives the identity. Mean-square continuity and locally bounded fourth moments justify differentiation in expectation by integrating the path derivative $rW(z)^2 e^{-rQ_z}$. In particular $P_r(\|W\|_\infty\le C\delta)\le 2\Phi(C)-1$. If the saddle is chosen at the enlarged radius $R=\delta\sqrt{L/\log L}$, the endpoint alone bounds $P_{r(R)}(\|W\|_\infty\le\delta)$ by $2\Phi(\delta/R)-1=O(\sqrt{\log L/L})$. Its logarithmic cost could still be small, but this event cannot have probability tending to one. An interior variance of order $\delta^2/L$ cannot justify a uniform maximum estimate at that scale. Path analyticity in log time holds in the strip $|\Im t|<\pi/2$, from the white-noise kernel. The covariance as a function of the time *difference* has the wider strip $|\Im t|<\pi$.

## 3. From determinants to the continuous supremum

In this section $u=2L$. For a probability measure $\mu$, the supremum event implies $\int W^2\,d\mu\le\delta^2$. The cell construction in section 1 supplies an asymptotically optimal choice at the precision $O(L^2)$. Take the uniform atomic probability on its $m$ selected points with $E_u\ge J(u+\log u)-O(u^2)$. The Euclidean ball of radius $\sqrt m\,\delta$ has volume at most $(C\delta)^m$ by the ball volume formula. Multiplying by the maximum Gaussian density gives
$$
 \log G(\delta)\le -\tfrac12 E_u(S)+O(m)
 \le -\tfrac12 J(u+\log u)+O(u^2).
$$
The density of the points per unit length in this construction is approximately $(2L-t)_+/\pi^2$. Exact finite-radius optimal design is unnecessary. Alternatively the elementary energy inclusion gives $G(\delta)\le 2H(\sqrt{2L+1}\,\delta)$. Indeed split at $2L$, where the early energy is at most $2L\delta^2$ on the early supremum event. The tail energy has mean $\delta^2/2$. Markov and Gaussian correlation give the claimed factor two. The expansion of $H$ yields the same upper coefficient.

**Finite-dimensional lower bound.** For any $k$ observation points and $Z=(W(t_i))$, tilt its law by $\exp(-\|Z\|_2^2/(2\eta^2))$. Its normalizing integral is $\det(I+\eta^{-2}K)^{-1/2}$. Every tilted coordinate has variance at most $\eta^2$, by the eigenvalue formula. Šidák's inequality on the tilted vector, followed by undoing the tilt, gives
$$
 P(\|Z\|_\infty\le\eta)\ge
 \det(I+\eta^{-2}K)^{-1/2}\,P(|N(0,1)|\le1)^k .
$$
This includes singular covariance matrices. The determinant is the sum of the principal minors of $\eta^{-2}K$, including the empty minor $1$. For $\eta$ a fixed positive multiple of $\delta$, each is at most $\exp(J(u+\log u)+O(u^2))$ by (1), since changing $u$ by a bounded amount changes $J$ by $O(u^2)$. With $k=O(u^2)$ the sum over all subsets costs only $\exp(O(u^2))$.

**Passage to paths.** There exists a mesh with $O(L^2)$ points on the active time interval for which only a constant-probability additional Gaussian event is needed. Here are the details.

1. Take the integer $b=\lceil2L\rceil$. By stationarity, $\sup_{t\ge b}|W(t)|$ has the law of $e^{-b/2}\sup_{t\ge0}|W(t)|$. Its probability to be at most $\delta$ is at least $G(1)>0$ (also used in Lemma 2.1 of Letwin–Sawhney).
2. On each unit interval in $[0,b]$ let $P_j$ be the degree $d$ Taylor polynomial at its midpoint $c$. On the complex circle $|z-c|=1$ the $L^2$-norm of the Gaussian integral defining $W(z)$ is $(2\Re(e^z))^{-1/2}\le C$, uniformly for $c\ge1/2$. The deterministic white-noise integrand is holomorphic there as an $L^2(dx)$-valued function by exponential domination. Its Taylor coefficients therefore have $L^2(dx)$-norm at most $C$, by Cauchy's formula. Applying the isonormal integral to the coefficients gives expected absolute values at most $C$. On the real interval $|t-c|\le1/2$ the expected supremum of the remainder is at most $C'2^{-d}$ by absolute summation. These local series give the continuous process version by equality on a countable dense set. Take $d=\lceil 2L/\log2\rceil$, so $bC'2^{-d}=o(\delta)$. Markov gives probability at least $1/2$ for the joint event of all remainders having norm at most $\delta/8$, for large $L$.
3. Under the affine cosine parametrization of a unit interval, $P_j$ is a trigonometric polynomial of degree $d$. Sample angles on a uniform mesh in $[0,\pi]$ of spacing at most $1/(2d)$ including the endpoints. Bernstein's trigonometric inequality gives $\|P_j\|_\infty\le2\max_{\rm mesh}|P_j|$, since its full periodic norm equals its norm on $[0,\pi]$. With sample values of $W$ at most $\delta/4$ and the above remainder bound, the full norm of $W$ there is at most $2(3\delta/8)+\delta/8<\delta$.

The mesh box, all-remainders event and tail box are symmetric convex constraints on jointly Gaussian linear observables. Gaussian correlation bounds the joint probability below by the product (use finite meshes, then continuity). Substituting $k=O(bd)=O(u^2)$ in the finite-dimensional bound proves
$$
 \log G(e^{-L})=-\tfrac12 J(2L+\log(2L))+O(L^2).
$$
This is the required matching lower bound. A deterministic Sobolev condition with energy radius $\delta/\sqrt L$ would shift $L$ to $L+\tfrac12\log L$. Even modeling the augmented derivative energy by the same determinant as $H$, that shift gives $-3/\pi^2$ for the logarithmic coefficient, and such a determinant comparison would itself require proof. The mesh tilt pays a bounded logarithmic cost for each coordinate. It does not require the maximum to be small with high probability under the original energy tilt.

## 4. Returning to the finite Brownian integral

The cutoff in the Brownian integration variable changes the second-order answer. The following comparison is at a moving *original Laplace time* $s=L$:
$$
 e^{-O(L^2)}G(\sqrt L\,\delta)
 \ \le\ F(\delta)\ \le\ G(2\sqrt L\,\delta)/G(1) \qquad(L\ \text{large}).       \tag{3}
$$
To prove it, couple $U(s)=Y(s)+e^{-s}U'(s)$ with $U'$ an independent copy of $U$, using Brownian increments after 1. Brownian scaling gives $(U(Lv))_{v\ge1}\overset d=L^{-1/2}(U(v))_{v\ge1}$. Hence the full-noise box on $s\ge L$ has probability $G(\sqrt L\,\delta)$. By Anderson's inequality the $Y$-box on this range has at least that probability. Conversely if $Y$ stays in the $\delta$-box and $\sup_{s\ge L}|U'(s)|\le1$, then $U$ stays in the $2\delta$-box there, since $e^{-s}\le\delta$. Independence and $G(\sqrt L)\ge G(1)$ give the upper bound in (3).

For the lower bound it remains to control $Y$ on $[0,L]$. Expand $Y(s)=\sum_{j\ge0}(-s)^j B_j/j!$ with $B_j=\int_0^1 x^j\,dB_x$, each of variance at most one. With $d=\lceil e^2 L\rceil$, the estimate $j!\ge(j/e)^j$ gives $\sum_{j>d} L^j/j!\le\sum_{j>d}e^{-j}=o(\delta)$. The supremum of the random tail is at most $\delta/2$ with probability at least $1/2$ by Markov. For $j\le d$ impose $|B_j|\le\delta e^{-L}/2$. The first terms then sum in absolute value to at most $\delta/2$, and Šidák gives probability at least $(c\delta e^{-L})^{d+1}=\exp(-O(L^2))$. Gaussian correlation combines the coefficient box, the tail event and the long-time $Y$-box. This proves (3).

At radius $\sqrt L\,\delta$, the argument of $J$ in the supremum estimate is
$$
 (2L-\log L)+\log(2L-\log L)=2L+O(1).
$$
Multiplication of the radius by 2 also changes this argument by $O(1)$. Substitution in (3) proves $\log F(e^{-L})=-2L^3/(3\pi^2)+O(L^2)$. In particular
$$
 \log F(e^{-L})-\log H(e^{-L})=\frac{2}{\pi^2}L^2\log L+O(L^2).
$$
An entropy comparison for the unit ball of the Laplace-transform RKHS would require its entropy and the comparison loss at this additive precision. The metric entropy correspondence alone supplies neither coefficient. Majorizing-measure bounds on the expected tilted supremum likewise do not evaluate the probability cost at the saddle. Here the principal-minor inequalities give both sides directly. [Kuelbs–Li](https://www.sciencedirect.com/science/article/pii/S0022123683711079) · [Li–Linde](https://doi.org/10.1214/aop/1022677459)

## 5. Inversion and the almost-sure conclusion

For $a=2/(3\pi^2)$, let $v=\log\log n$, $x=(v/(2a))^{1/3}$, and $L=-\log F^{-1}((\log n)^{-1/2})$. Continuity and strict increase of $F$ are part of Letwin–Sawhney Theorem 1.1. Thus $L\to\infty$ and $|a(L^3-x^3)|\le K L^2$ for an absolute $K$. Since $L^2+Lx+x^2\ge L^2$, one gets $|L-x|\le K/a$. Define
$$
 f(n)=\sqrt n\,\exp\!\left[-(3\pi^2/4)^{1/3}(\log\log n)^{1/3}\right].
$$
The quantile divided by $e^{-x}$ lies between $e^{-K/a}$ and $e^{K/a}$. By the almost-sure quantile-normalized liminf of 1, **for Lebesgue-almost every $t$**,
$$
 0<e^{-K/a}\le\liminf_{n\to\infty}\frac{M_n(t)}{f(n)}\le e^{K/a}<\infty .
$$
Indeed fair independent signs have the binary-digit law outside the dyadic null set. An independent constant sign converts the polynomial to the zero-indexed one in the preprint and changes its norm by at most one. Since $f(n)\to\infty$, removing that sign and passing to the marginal law preserve the conclusion. This determines the elementary order of the lower envelope. Salem–Zygmund supply the upper envelope as in the question.

More generally, if $\log F(e^{-L})=-aL^3+cL^2\log L+dL^2+o(L^2)$, first $L/x\to1$ and factorization gives $L-x=O(\log x)$. Dividing the identity by $L^2$ now gives $L-x=(c\log x+d)/(3a)+o(1)$, since replacing $(L^2+Lx+x^2)/L^2$ by 3 costs $O((\log x)^2/x)$ in this equation. The power of $v$ is $-c/(9a)$. Replacing the $dL^2+o(L^2)$ term by $O(L^2)$ gives bounded multiplicative error. In particular no derivative asymptotic for $F$ is needed. Here $c=0$. Existence of $d$ would give the multiplier $e^{-d/(3a)}$.

At order $L^2$ the energy regularization and endpoint correction, the volume of the mesh box, the finite-dimensional tilt probability and the $[0,L]$ part of $Y$ can all contribute. The bounds in this proof spend $O(L^2)$ on each. They give neither a limiting coefficient for $F$ at that order nor evidence that such a coefficient must be non-explicit. The deterministic two-sided inversion used above is checked in [SharpInversion.lean](../../Erdos/Problem524/SharpInversion.lean).

## 6. Numerical evidence and reproduction

[The probe](../../scripts/524/sharp_smallball_probe.py) uses Gauss–Legendre Nyström matrices with entries $\sqrt{w_iw_j}/(e^{t_i}+e^{t_j})$. In spectrum mode it computes nodes, weights, eigenvalues, and the energy saddle at the requested decimal precision. The JSON reports eigenvalues above the absolute eigensolver roundoff scale. The number of stored digits describes arithmetic on a finite matrix. Continuum accuracy is assessed separately by increasing both the integration endpoint and the quadrature order.

The three eigenvalues $\lambda_1,\lambda_{10},\lambda_{20}$ are approximately $0.436659493186527462591$, $1.3682354746448414\cdot10^{-5}$, and $3.69994173936938\cdot10^{-8}$. The 180-node and 260-node calculations agree on the digits displayed. The first is close enough to $1/2$ that keeping only a leading eigenvalue would severely misrepresent the high-tilt regime.

Let $S=r\delta^2-D(r)$ and $s=\log r$. The next table gives the saddle log bound, the discretized probability by contour inversion, the slope diagnostic $b_s=(D(r)-s^3/(12\pi^2))/s^2$, and the residual $d_H=(\log H+(2L^3/3+2L^2\log L)/\pi^2)/L^2$. Under the hypothetical two-term determinant expansion these latter columns would converge to the constants in section 2.

| $L$ | $s$ | $S$ | $\log H$ (contour) | $b_s$ | $d_H$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 4.430495 | -2.548820 | -3.658050 | 0.17079 | -0.63896 |
| 4 | 9.411379 | -13.510379 | -15.087170 | 0.11937 | -0.39184 |
| 6 | 14.027882 | -36.604571 | -38.493893 | 0.10618 | -0.30090 |
| 8 | 18.484665 | -75.497350 | -77.620754 | 0.10000 | -0.25106 |
| 12 | 27.154296 | -214.905573 | -217.372417 | 0.09396 | -0.19541 |
| 16 | 35.646306 | -459.696938 | -462.415380 | 0.09097 | -0.16371 |

The contour calculation inverts the Laplace transform on the line $r(1+it)$. After extracting $e^S$, the correction is
$$
 \frac1\pi\int_0^\infty\Re\left[
 \frac{e^{it r\delta^2}}{1+it}\prod_j(1+it\,2rb_j)^{-1/2}\right]\,dt .
$$
This is ordinary Laplace inversion for the continuous CDF of the finite sum. For $B>0$, retaining the $k$ factors with $B\,2rb_j\ge1$ bounds the omitted absolute integral by $2\prod(B\,2rb_j)^{-1/2}/(\pi k)$ for $k>0$, with the product over the retained factors. The calculation uses the absolute tolerance $10^{-9}$ on this correction to resolve the six displayed log-probability decimals for the finite matrices. It includes an adaptive double-precision quadrature error estimate. At $L=16$ the 180-node value of $S$ was $-459.42854$. Increasing to 260 nodes gives $-459.69693818$, independently reproduced as $-459.69693847$ by the 520-node factor method. Finite-size variation of $b_s$ and $d_H$ precludes identifying a limiting constant from these data.

For path sampling the program factors the joint Gram matrix of integration and observation points by successive Cauchy pivots. After conditioning at $p$, the residual kernel acquires a factor $\tanh((t-p)/2)$ on each side by the Schur complement formula. Applying these signed products avoids subtracting nearly equal covariances. An SVD of the quadrature-weighted rows gives all tilt shrinkage factors. Directions in their null space keep their original variance. The program draws independent normal mode coefficients under the tilt and reweights by $e^{r(Q-\delta^2)}1_{Q\le\delta^2}$ to estimate $H/e^S$.

Tilted variances divided by $\delta^2$ follow. The first column of variances independently checks the boundary identity. The interior columns also show variation on the active interval.

| $L$ | $0$ | $L/2$ | $L$ | $3L/2$ | $2L$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 1.00000 | 0.21348 | 0.16602 | 0.13059 | 0.09623 |
| 4 | 1.00000 | 0.12405 | 0.09812 | 0.07340 | 0.04861 |
| 6 | 1.00000 | 0.09055 | 0.07040 | 0.05040 | 0.03039 |
| 8 | 1.00000 | 0.07187 | 0.05496 | 0.03807 | 0.02118 |
| 12 | 1.00000 | 0.05120 | 0.03823 | 0.02526 | 0.01229 |
| 16 | 1.00000 | 0.03988 | 0.02931 | 0.01874 | 0.00816 |

The next table estimates the tilted probability that the maximum on the observation grid is at most $C\delta$. The final column is an independent importance-sampling check on the contour calculation, with one Monte Carlo standard error on the log scale. There are 16,000 paths per row, giving binomial standard errors at most 0.004 for the probability columns. Sampling errors exclude quadrature, grid and tail truncation. Grid maxima can miss excursions between observations or after the integration endpoint.

| $L$ | $C=1/2$ | $C=1$ | $C=2$ | $\log H$ (importance sampling) |
|---:|---:|---:|---:|---:|
| 2 | 0.1428 | 0.6329 | 0.9536 | -3.658 ± 0.007 |
| 4 | 0.0767 | 0.6289 | 0.9539 | -15.079 ± 0.010 |
| 6 | 0.0537 | 0.6467 | 0.9532 | -38.492 ± 0.012 |
| 8 | 0.0448 | 0.6606 | 0.9533 | -77.634 ± 0.014 |
| 12 | 0.0424 | 0.6683 | 0.9559 | -217.348 ± 0.017 |
| 16 | 0.0491 | 0.6696 | 0.9565 | -462.460 ± 0.021 |

For $L\le8$, moving from 80 integration nodes on $[0,34]$ with observation spacing 0.05 to 140 nodes on $[0,42]$ with spacing 0.025 changed the $C=1$ estimates by at most 0.0052 across independent seeds. For $L=12,16$ the 520-node runs on $[0,64]$ gave 0.6639 and 0.6689 at spacing 0.025. The table uses spacing 0.00625. The discarded energy in the untilted trace beyond endpoint $T_0$ is exactly $e^{-T_0}/2$. These refinements assess numerical stability. A certified two-sided discretization error for the continuous tilted supremum remains unavailable.

To reproduce the displayed tables from the repository root, use Python with mpmath, SciPy and NumPy, or invoke the script with its inline uv dependency declaration. The command lines specify the actual experiments. The smaller meshes above were sensitivity checks.

```sh
probe=scripts/524/sharp_smallball_probe.py
uv run "$probe" spectrum --L 2 4 6 8 --end 52 --nodes 180 --digits 60 --cdf-atol 1e-9
uv run "$probe" spectrum --L 12 16 --end 60 --nodes 260 --digits 70 --cdf-atol 1e-9
uv run "$probe" paths --L 2 4 6 8 --end 42 --nodes 140 --grid 1681 --samples 16000 --batch 250 --seed 525 --C 0.5 1 2
uv run "$probe" paths --L 12 16 --end 64 --nodes 520 --grid 10241 --samples 16000 --batch 250 --seed 524 --C 0.5 1 2
```
