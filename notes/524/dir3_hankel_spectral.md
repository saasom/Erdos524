# Direction 3. Counting the spectrum of the weighted Cauchy operator

Put \(B=\log(1/\tau)\). The rational interpolation and compression arguments below give
\[
 N(e^{-B})=\frac{B^2}{2\pi^2}+O(B\log B).
\]
The continuum proof is in this note. The companion Lean module verifies the finite Gaussian identities, variational inequalities and finite-grid interpolation identity. The second-order coefficients in the numerical section are conjectural.

## Normalization

Under \(u=e^{-2s}\), conjugating \(2uv/(u+v)\) by the two square-root Jacobians gives \(\sqrt{uv}/(u+v)\). Write its kernel in the time coordinate as \(K(s,t)=e^{-s-t}C(s-t)\), \(C(x)=\mathrm{sech}(x)\). The Cauchy representation \(1/(u+v)=\int_0^\infty e^{-uy}e^{-vy}dy\) gives a Gram factorization. Its weighted feature map is Hilbert-Schmidt with norm squared \(1/2\), hence the covariance has trace \(1/2\). Compression to \(0<u<\epsilon\) has trace \(\epsilon/2\); the interaction across the cut must still be controlled.

With inverse Fourier measure \(d\xi/(2\pi)\), the multiplier is \(m(\xi)=\pi\,\mathrm{sech}(\pi\xi/2)\). Integrating \(e^{i\xi z}/\cosh z\) around a rectangle of height \(i\pi\) and taking the residue at \(i\pi/2\) gives \((1+e^{-\pi\xi})m(\xi)=2\pi e^{-\pi\xi/2}\). The superlevel triangle is \(2s+\pi|\xi|/2\le B+O(1)\). Its two frequency halves give
\[
 \frac{2}{\pi^2}\int_0^{B/2}(B-2s)\,ds=\frac{B^2}{2\pi^2}.
\]
The exact phase volume has linear coefficient \(\log(2\pi)/\pi^2\), by integrating \(\operatorname{arcosh}(\pi e^{B-2s})\) up to \((B+\log\pi)/2\) and using \(\operatorname{arcosh}z=\log(2z)+O(z^{-2})\) for \(z\ge2\). This calculation gives no error estimate for replacing the spectral count by the phase volume.

Laptev's leading theorem already covers this kernel with \(\alpha=1,\ \beta=\gamma=1/2,\ \rho=1\). His proof uses a time-frequency concentration lemma. Letwin–Sawhney give the quantitative comparison for the Littlewood problem. [Laptev, equation (3)](https://www.ma.ic.ac.uk/~alaptev/Papers/MatZam74.pdf) and [Letwin–Sawhney, Appendix A](https://arxiv.org/html/2604.19294v1#A1).

## The interpolation grid

Use a parameter \(b\to\infty\) near \(B\). The potential of one interpolation node is \(g(x)=-\log|\tanh x|\), with \(g(0)=+\infty\). It is decreasing on the positive half-line and is \(O(e^{-2|x|})\) at infinity. Expanding \(\log(1+e^{-2x})-\log(1-e^{-2x})\) and integrating its positive series gives
\[
 \int_{\mathbb R}g(x)dx=2\sum_{k\ge0}(2k+1)^{-2}=\pi^2/4.
\]
Evenness now yields an exact identity for the signed affine density \(q_b(x)=2(b-2x)/\pi^2\):
\[
 2\int_{\mathbb R}g(s-x)q_b(x)dx=b-2s.
\]

On \(J=[d,b/2]\), take the points \(p_j\) where \(\int_d^{p_j}q_b=j-1/2\), \(1\le j\le\lfloor\int_Jq_b\rfloor\). These nodes are explicit by the quadratic formula. In cumulative-mass coordinates the discrepancy between node count and mass on any interval is at most two, by rounding its endpoints. For both choices of \(d\) below, \(\sup_J q_b=O(b)\), giving separation at least \(c/b\) between consecutive points.

Set \(h=b^{-2}\), \(g_h=\min(g,g(h))\). Layer cake up to height \(g(h)\) compares counts and masses on intervals, so uniformly in \(s\)
\[
 \left|\sum_j g_h(s-p_j)-\int_Jg_h(s-x)q_b(x)dx\right|\le2g(h)=O(\log b).
\]
Restoring \(g\) in the integral costs \(O(bh)\) since \(\int_{-h}^h(g(x)-g(h))dx=O(h)\), by \(|g'(x)|=2/|\sinh(2x)|\le1/|x|\).

* **Upper construction.** Take \(d=-\log b\). For \(0\le s\le b/2\), discarding the negative density beyond \(b/2\) increases the convolution. The omitted positive density on \(x<d\) costs \(O((b+|d|+1)e^{2d})=O(1)\) by exponential decay. Thus \(2\sum_j g(s-p_j)\ge b-2s-O(\log b)\), even if one node is omitted, since its contribution to the truncated sum is at most \(g(h)\). There are \(b^2/(2\pi^2)+O(b\log b)\) nodes.
* **Lower construction.** Take \(d=0\). At \(s=p_i\) all terms other than the self term are unchanged by truncation, by separation. Discarding \(x<0\) decreases the convolution. Removing the negative tail costs at most a constant since \(\int_0^\infty y g(y)dy<\infty\) and \(s\le b/2\). Therefore \(2\sum_{j\ne i}g(p_i-p_j)\le b-2p_i+O(\log b)\), uniformly in \(i\). There are exactly \(\lfloor b^2/(2\pi^2)\rfloor\) nodes.

## Upper bound by separable approximation

For \(x,y,a>0\),
\[
 \frac1{x+y}-\frac{2a}{(x+a)(y+a)}
 =\frac{x-a}{x+a}\frac{y-a}{y+a}\frac1{x+y}.
\]
Multiply by the kernel weights and iterate with \(a_j=e^{-2p_j}\). At each step the subtracted kernel is positive of rank one, with both features multiplied by the preceding product. Nodes outside the integration domain are admissible. Writing \(D(s)=\prod_j\tanh(s-p_j)\), the final residual is \(D(s)K(s,t)D(t)\); the two signs from the change of variables cancel. The positive residual satisfies
\[
 \|K-K_R\|_{\rm op}\le\|K-K_R\|_{\rm HS}\le\operatorname{Tr}(K-K_R)
 =\int_0^\infty e^{-2s}D(s)^2ds\le e^{-b}b^{O(1)}.
\]
Indeed on \(0\le s\le b/2\) the integrand is at most \(e^{-b+O(\log b)}\); on the remaining half-line the integral is at most \(e^{-b}/2\). Take \(b=B+C\log B\) with \(C\) larger than the absolute polynomial-loss exponent. Then the error is strictly below \(e^{-B}\). The number of nodes bounds the rank and proves the upper estimate.

## Lower bound by interval averages and Cauchy minors

Use the lower grid and \(I_i=[p_i,p_i+\eta]\), \(\eta=b^{-4}\). The width is chosen to make the total logarithmic variation \(O(b^3\eta)=o(1)\) while losing only a polynomial in normalization. Compress to the orthonormal functions \(\eta^{-1/2}1_{I_i}\), obtaining a matrix \(G\). For each subset \(S\), multilinearity in the rows and then the columns gives
\[
 \det G_S=\eta^{-|S|}\int_{\prod_{j\in S} I_j^2}
       \det[K(s_j,t_k)]_{j,k\in S}\prod_{j\in S}ds_j\,dt_j .
\]
Both sequences of arguments are strictly ordered. The Cauchy double alternant applied to \(e^{2s_j},e^{2t_k}\) makes every integrand positive. The ratio of the full pointwise determinant to the one deleting \(i\) is
\[
 e^{-s_i-t_i}\mathrm{sech}(s_i-t_i)
 \prod_{j\ne i}\frac{|\sinh(s_i-s_j)\sinh(t_i-t_j)|}
 {\cosh(s_i-t_j)\cosh(t_i-s_j)} .
\]
This follows by cancelling factors in the Cauchy determinant
\(\prod_{j<k}(x_k-x_j)(y_k-y_j)/\prod_{j,k}(x_j+y_k)\).
The formula itself follows by clearing denominators, factoring the two Vandermondes by antisymmetry and comparing residues at \(x_1=-y_1\) inductively for the constant.

At the centers the ratio is \(\exp[-2p_i-2\sum_{j\ne i}g(p_i-p_j)]\). On the integration box the log-cosh derivatives are bounded by one and the log-absolute-sinh derivatives by \(O(b)\), since distinct intervals are at least \(c/(2b)\) apart. There are \(O(b^2)\) factors. The logarithm thus differs from its central value by \(O(b^3\eta)\). The lower-grid estimate bounds the ratio below by \(e^{-b}b^{-C}\) uniformly in all variables. Multiplying by the positive minor and integrating introduces a factor \(\eta^2/\eta=\eta\) for the deleted index. Hence
\[
 (G^{-1})_{ii}=\det G_{-i}/\det G\le\eta^{-1}e^b b^C,\qquad
 \lambda_{\min}(G)^{-1}\le\operatorname{Tr}(G^{-1})\le e^b b^{O(1)} .
\]
Take \(b=B-C'\log B\) to absorb this polynomial. Min-max gives at least \(\lfloor b^2/(2\pi^2)\rfloor\) eigenvalues at or above \(e^{-B}\). This proves the two-sided estimate. The determinant comparison controls all linear combinations, including those with cancellation between intervals.

## Fourier sampling and the Sobolev norm

A global Fourier grid covering \([0,B/2]\) and \(|\xi|\le2B/\pi\) has about \(B^2/\pi^2\) modes. Frequency spacing \(2\pi/a\) periodizes the kernel with period \(a\). Disjoint windows give orthogonality in the domain, while the covariance form has nonzero off-block entries.

There is an elementary way to repair the block construction. On any oriented rectangle \(s\le t\), write \(C(t-s)=2e^{-(t-s)}/(1+z)\), \(z=e^{-2(t-s)}\). Expanding \(1/(1+z)\) about \(1/2\) through degree \(k-1\) leaves error at most \(3^{-k}\) on \([0,1]\). The polynomial times \(e^{-(t-s)}\) has separation rank at most \(k\). Partition into blocks of length \(a=\sqrt B\) up to the first endpoint \(S\ge(B+\log 8)/2\). The tail diagonal block has norm at most \(e^{-2S}/2\). Pair each finite block with its entire right-hand tail once and include the transposes. This costs \(O(k B/a)\) rank.

On each diagonal block add all images \(C(s-t+ma)\), \(m\ne0\), to form periodic convolution inside the weights. For each sign of \(m\) the argument has fixed sign. The polynomial just constructed works for all images; summing each exponential in \(m\) is a geometric series leaving rank at most \(k\) per sign. The image error is \(O(3^{-k})\) uniformly for \(a\ge1\), since the leading exponentials sum to a bounded geometric series. Thus the difference between the original kernel and this weighted periodic block model is a rank \(O(kB/a)\) kernel plus an error of norm bounded by \(O(3^{-k})+e^{-2S}/2\). Indeed the weighted pointwise approximation error is \(O(3^{-k}e^{-s-t})\) on disjoint rectangles, which gives the Hilbert-Schmidt bound. Take \(k=O(B)\) large enough to make the total norm error below \(e^{-B}/4\).

The periodic convolution has exact eigenvalues \(m(2\pi j/a)\), by integrating its Fourier series coefficients. The ordered eigenvalues after weighting are bracketed by those of the convolution times \(e^{-2s_{\rm right}}\) and \(e^{-2s_{\rm left}}\): apply singular-value min-max to the product of its square root and the invertible multiplication on that block. For a fixed constant multiple of \(e^{-B}\) the resulting counts are bounded by the endpoint sums for the triangle, with \(O(a+1)\) error per block by rounding and the bounded logarithmic symbol error. The endpoint sums differ by \(O(Ba+B)\). Intersecting a trial space with the kernel of the rank perturbation loses at most its rank. The norm perturbation shifts the threshold by at most a fixed fraction. These estimates give the weaker two-sided remainder \(O(Ba+B^2/a)=O(B^{3/2})\). This explains the correction needed to a proof with unmodified disjoint Fourier modes.

For the \(H^1\) energy of \(Y\) with covariance \(K\), embed \(Y\) as \((Y,Y')\) in two copies of \(L^2\). Its covariance entries are \(K,\partial_s K,\partial_t K,\partial_s\partial_t K\) in the corresponding positions. Differentiating the separated features gives **one** vector-valued feature per node. The residual is the Gram kernel of \(a(s)\Phi_s\) and \((a(s)\Phi_s)'\), with \(a=e^{-s}D\), \(\langle\Phi_s,\Phi_t\rangle=C(s-t)\). One can take \(\Phi_s(\xi)=e^{is\xi}\) in the Fourier measure \(m(\xi)d\xi/(2\pi)\); its finite second moment justifies Hilbert-space differentiation. These features have norm one, derivative norm squared \(-C''(0)=1\), and zero mixed inner product at coincidence. Thus the residual trace is \(\int(2a^2+(a')^2)ds\). Each summand in \(D'\) omits one node and has a bounded derivative factor. The upper-grid estimate allowed precisely these omissions. There are \(O(b^2)\) terms, so the polynomial-loss estimate on the inner region and exponentially weighted tail still give \(e^{-b}b^{O(1)}\). Compression onto the first component gives the reverse count bound. This proves the same leading constant and \(O(B\log B)\) remainder for this Sobolev energy. Fixed derivative rescalings, including from time dilation, only affect constants in the trace estimate.

If the intended operator is instead the scalar sum \(K+\partial_s\partial_tK\), its stationary multiplier inside the weights is \((2+\xi^2)m(\xi)\). This also gives the same count. For \(0<\eta\le1/2\),
\[
 m(\xi)\le (2+\xi^2)m(\xi)\le C\eta^{-2} m((1-\eta)\xi)
\]
by the exponential tail and boundedness of \(z^2 e^{-\pi z/2}\). Plancherel gives the corresponding form inequalities after extending weighted test functions by zero. With \(\beta=1-\eta\), the upper comparison kernel is, up to \(C\eta^{-2}\), \(e^{-s-t}C((s-t)/\beta)/\beta\). Dilating \(s=\beta x\) gives \(e^{-\beta(x+y)} C(x-y)\). The upper rational proof applies with \(q_b(x)=2(b-2\beta x)/\pi^2\), endpoint \(b/(2\beta)\), and leading node count \(b^2/(2\beta\pi^2)\); all error bounds are uniform for \(1/2\le\beta\le1\) by the displayed construction. Take \(\eta=1/B\). The scalar prefactor shifts the logarithmic threshold by \(O(\log B)\), and \(1/\beta=1+O(1/B)\). The upper count is therefore \(B^2/(2\pi^2)+O(B\log B)\). The lower comparison is the already proved count for \(K\).

## Gaussian probabilities

For independent standard normal coordinates and nonnegative eigenvalues, write \(Q=\sum_i\lambda_i Z_i^2\) and \(L(r)=\log\mathbb E e^{-rQ}\). The scalar Gaussian integral and product measure give \(L(r)=-\tfrac12\sum_i\log(1+2r\lambda_i)\). Integrating \(r/(1+2r\tau)\) from zero to each eigenvalue gives the exact layer formula
\[
 -L(r)=r\int_0^\infty \frac{N(\tau)}{1+2r\tau}\,d\tau .
\]
The infinite trace-class case follows by monotone convergence in the nonnegative sum and bounded convergence for the Laplace expectation. Markov on the closed ball and splitting the expectation on the open ball give respectively
\[
 P(Q\le\delta)\le e^{L(r)+r\delta},\qquad
 P(Q<\delta)\ge e^{L(r)}-e^{-r\delta}.
\]
In particular the second inequality gives \(\tfrac12 e^{L(r)}\) whenever \(e^{-r\delta}\le e^{L(r)}/2\). For a genuine tilt \(dP_r=e^{-rQ-L(r)}dP\), a window \([a,\delta]\) gives \(P(Q\le\delta)\ge e^{L(r)+ra}P_r(a\le Q\le\delta)\). A positive universal constant multiplying \(e^{L(r)+r\delta}\) is impossible: take one eigenvalue \(1\), \(r=1\) and \(\delta\downarrow0\). The probability tends to zero and the proposed exponential tends to \(1/\sqrt3\). [Letwin–Sawhney, proof of Proposition A.5](https://arxiv.org/html/2604.19294v1#A1.SS2).

In the layer integral put \(y=\log(2r)\), \(\ell=\log(1/\tau)\). The weight is \(\tfrac12(1+e^{\ell-y})^{-1}\); replacing it by \(\tfrac12 1_{\ell\le y}\) costs \(O(y^2)\) because the difference is bounded by \(\tfrac12 e^{-|\ell-y|}\) and \(N(e^{-\ell})=O(1+\ell^2)\) for \(\ell\ge0\), zero for \(\ell<0\). Thus the proved count implies
\[
 -L(r)=\frac{\log^3 r}{12\pi^2}+O((\log r)^2\log\log r).
\]
For \(D=\log(1/\delta)\), take \(r=1/\delta\) in Markov and \(r=D^4/\delta\) in the lower bound. Since \(D^4\gg-L(D^4/\delta)\), the half-expectation condition holds for large \(D\). Substitution gives \(\log P(Q<\delta)=-D^3/(12\pi^2)+O(D^2\log D)\). This comparison concerns the Gaussian energy. Transferring it to the Littlewood polynomial lower envelope requires the other tracks.

## Numerical precision and second-order terms

The Python script uses Gauss–Legendre panels in \(s\), with weights \(w_i\). It never diagonalizes the dense covariance in double precision. The initial Nyström matrix is \(d_i C(s_i-s_j)d_j\), \(d_i=\sqrt{w_i}e^{-s_i}\). At a pivot \(p\) subtract the outer product of the column \(d_i C(s_i-s_p)\) with itself. The exact residual retains the same form with \(d_i\gets d_i\tanh(s_i-s_p)\), by the interpolation identity. Choose the largest absolute \(d_i\) at each step. The squared singular values of the rectangular factor are computed by LAPACK's preconditioned Jacobi SVD. The remaining discrete trace is \(\sum_i d_i^2\). The spatial cutoff also has an additive eigenvalue error bound \(e^{-2S}/2\): in feature space the Gram operator is a sum of the two positive contributions from before and after \(S\), and the second has that trace. An analytic bound controls the exact quadrature error, and the mesh comparisons below test the floating-point calculation.

The following runs evaluate the requested top 500. The configurations record the meshes actually compared. With NumPy 2.5.5 and SciPy 1.18.1, from the repository root:

~~~sh
OPENBLAS_NUM_THREADS=1 python scripts/524/hankel_spectrum.py --count 500 --end 96 --panels 128 --order 64 --pivots 1100 --log-r 30 45 60 75 90 105 > spectrum.csv
OPENBLAS_NUM_THREADS=1 python scripts/524/hankel_spectrum.py --count 500 --end 92 --panels 92 --order 64 --pivots 1150 > comparison.csv
~~~

For the first run the exact quadrature error in trace norm is below \(6.3\times10^{-74}\). To see this, integrate the covariance in **feature space**, where its nonzero eigenvalues agree with the time operator by the singular-value decomposition of the Gram factor. The integrand \(e^{-2s}\Phi_s\otimes\Phi_s^*\) extends holomorphically as \(e^{-2z}\Phi_z\otimes\Phi_{\bar z}^*\) on \(|\Im z|<\pi/4\). Its trace norm is \(e^{-2\Re z}/\cos(2\Im z)\), by continuing the Fourier identity for \(C\) to \(2i\Im z\). On a panel of width \(3/4\), the Bernstein ellipse of parameter \(\rho=4\) has \(|\Im z|\le0.703125\), \(\Re z\ge-0.421875\) and hence trace norm at most \(M=14.195\). The Chebyshev coefficients of order \(k\ge1\) have norm at most \(2M\rho^{-k}\) by the Cauchy integral on the circle in the Joukowski coordinate. Dropping degrees 128 and higher costs at most \(2M\rho^{-128}/(1-\rho^{-1})\) uniformly. The 64-point Gauss rule is exact through degree 127, has positive weights summing to the panel length, and the integral has the same mass. Multiplying the uniform bound by \(2S\) proves the estimate. This argument concerns exact nodes, weights and arithmetic.

The largest relative difference over the 500 values was \(1.38\times10^{-14}\). Changing the first rule to order 56 and 1050 pivots gave \(1.94\times10^{-14}\) agreement. The discrete residual trace in the first run was \(1.23\times10^{-61}\). These are empirical digit checks. Independently, \(\mathrm{Tr}(H^2)=\log2-1/2\): integrate \(uv/(u+v)^2\) over the square using \(v=uw\) on the lower triangle. The first 500 computed eigenvalues give \(\sum\lambda_k=0.4999999999999992\), \(\sum\lambda_k^2=0.1931471805599448\).

| \(k\) | \(\lambda_k\) | \(k-\ell_k^2/(2\pi^2)\) | After also subtracting \(c_*\ell_k\) |
|---:|---:|---:|---:|
| 1 | 0.436659493186527 | 0.96521742 | 0.75272555 |
| 50 | 3.29288240517276e-13 | 8.14961266 | 0.77887130 |
| 100 | 7.04710346371606e-19 | 11.49860983 | 0.78004900 |
| 200 | 6.96356510484158e-27 | 16.22641319 | 0.78087745 |
| 500 | 9.40949643071713e-43 | 25.59778222 | 0.78161048 |

Here \(\ell_k=-\log\lambda_k\), and the candidate slope is \(c_*=\log(4\pi)/\pi^2=0.256446372530385\). An unconstrained straight-line fit over indices 200–500 gives slope 0.25646575. At jumps the residuals are consistent with the more specific expression
\[
 k=\frac{(\ell_k+\log(4\pi))^2}{2\pi^2}+\frac{11}{24}+O(1/\ell_k).
\]
For example, fitting the residual after subtracting the proposed linear term to a quadratic in \(1/\ell_k\) on indices 400–500 gives intercept 0.78286833, compared with \(\log^2(4\pi)/(2\pi^2)+11/24=0.78286933\). The fit conditions on the candidate slope; neither constant follows from this fit. Across a threshold the count jumps by one, so even an asymptotically exact smooth formula at the jump locations produces a staircase residual over arbitrary thresholds.

| \(x=\log r\) | \(-L(r)\) | After subtracting \(x^3/(12\pi^2)\) |
|---:|---:|---:|
| 30 | 311.461770218387 | 83.4891070231 |
| 45 | 949.638607147756 | 180.230868864 |
| 60 | 2137.51147647863 | 313.730170917 |
| 75 | 4046.05711411265 | 483.984251687 |
| 90 | 6846.25373189514 | 690.991825623 |
| 105 | 10709.0801229365 | 934.752188440 |

These sums use all 1100 factor singular values, including the guard spectrum. The trace bound times \(r\) bounds the log-Laplace error from the discarded positive residual of the discrete matrix, since \(z\mapsto\log(1+2rz)/2\) has derivative at most \(r\).

A free quadratic fit to the cubic residual for \(x=60,75,90,105\) gives \(a_2=0.08167365\), \(a_1=0.32433913\). There is a check relating the conjectures. Write \(A=1/(2\pi^2)\), \(d=\log(4\pi)\). If the jump formula above holds, the mean staircase correction in the layer integral is \(-1/2\). Indeed the consecutive ideal jumps are unit steps in \(z=A(\ell+d)^2+11/24\); integrating the zero-mean periodic sawtooth against \(d\ell/dz\) gives a bounded primitive by integration by parts away from \(\ell=0\). Errors \(O(1/\ell_k)\) in jump ordinates shift their \(\ell\)-locations by \(O(1/\ell_k^2)\), contributing \(O(\log x)\) in total. The logistic smoothing amounts to averaging the sharp integral at \(x+\log 2+Z\) for a centered logistic variable \(Z\) with variance \(\pi^2/3\). Its variance follows by integrating the geometric series of its positive tail. Expanding the resulting cubic gives the conditional predictions
\[
 a_2=\frac{\log(8\pi)}{4\pi^2}=0.08166921633,\qquad
 a_1=\tfrac12\left[A\log^2(8\pi)+11/24-1/2+A\pi^2/3\right]=0.3258155538 .
\]
After fixing this \(a_2\), the last pair of \(x\)-values gives secant slope 0.32519367 for the linear term. The finite data do not distinguish a constant from a logarithmic remainder in the determinant expansion.

The proof above loses \(O(\log b)\) in potential discretization and in passing from inverse diagonal entries to the least compression eigenvalue. An \(O(\log b)\) threshold shift costs \(O(b\log b)\) eigenvalues. The missing linear coefficient also includes a boundary contribution: using just the phase-volume coefficient gives a residual still growing visibly across the computed range. A bound \(A B^2+c_1 B+O(\log B)\) would require resolving the effective threshold to \(O((\log B)/B)\) after its constant shift. Existing power-law Hankel asymptotics for logarithmic symbol singularities concern another scale; they do not supply this estimate. Related Carleson embedding bounds use extremal Blaschke products, consistent with the factors in the interpolation identity. [Pushnitski–Yafaev](https://arxiv.org/abs/1601.00882) and [Parfenov, §2](https://www.mathnet.ru/links/8e7cbcd59494517dc8323b91ec247ce5/sm1975_eng.pdf).

## Lean verification

The root module imports the spectral module. The finite formulas use the product of standard Gaussian measures; the matrix law follows by pushing this product through an orthonormal eigenbasis. The counting results cover real and complex inner-product spaces, threshold multiplicities, a maximizing trial space, finite-rank perturbations and the operator-norm approximation bound. The explicit Cauchy approximation returns factors with one inner coordinate per node and proves the entrywise residual formula. Frequency-window comparison reuses the Fourier Gram order lemma from Problem 1144. The inspected Problem 520 Fejér and Parseval results use other profiles; no prolate estimate is imported into the proof.

The requested Lake target built successfully. A separate importing file ran off-module axiom checks on the public declarations, including the matrix Gaussian law, both lower bounds, the trial-space theorem and the Cauchy factorization. All new declarations used only the standard three axioms. The continuum potential estimate, determinant compression, Sobolev extension and transfer of asymptotics are paper proofs here.
