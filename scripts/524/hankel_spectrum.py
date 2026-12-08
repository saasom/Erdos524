#!/usr/bin/env python3
r"""Relative-accuracy Nyström spectrum of weighted sech on the half-line.

Example: OPENBLAS_NUM_THREADS=1 python hankel_spectrum.py --count 500 \
    --end 96 --panels 128 --order 64 --pivots 1100 --log-r 30 45 60
Refine the mesh, endpoint and pivot count independently when assessing digits.
Dependencies: NumPy and SciPy.
"""
import argparse
import sys

import numpy as np
from scipy.linalg.lapack import dgejsv
from scipy.special import roots_legendre


def spectrum(end, panels, order, pivots):
    nodes, weights = roots_legendre(order)
    half = end / (2 * panels)
    s = (half * (nodes + 1 + 2 * np.arange(panels)[:, None])).ravel()
    weights = np.tile(half * weights, panels)
    # At every step the residual is diag(d) sech(s_i-s_j) diag(d).
    d = np.exp(-s) * np.sqrt(weights)
    factor = np.empty((len(s), pivots), order="F")
    for k in range(pivots):
        p = np.argmax(np.abs(d))
        gaps = s - s[p]
        factor[:, k] = d / np.cosh(gaps)
        d *= np.tanh(gaps)
    # Preconditioned Jacobi SVD for a column-scaled matrix. Forming F F^T
    # numerically would destroy the small eigenvalues before diagonalization.
    sv, _, _, scale, _, info = dgejsv(
        factor, joba=0, jobu=3, jobv=3, overwrite_a=True
    )
    if info:
        raise ArithmeticError(f"DGEJSV returned {info}")
    return (sv * (scale[0] / scale[1])) ** 2, np.dot(d, d)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for key in ("count", "panels", "order", "pivots"):
        p.add_argument("--" + key, required=True, type=int)
    p.add_argument("--end", required=True, type=float)
    p.add_argument("--log-r", nargs="*", type=float, default=[])
    args = p.parse_args()
    if not (np.isfinite(args.end) and 0 < args.count <= args.pivots <= args.panels * args.order
            and min(args.end, args.panels, args.order) > 0):
        p.error("require positive grid and count <= pivots <= nodes")
    ev, residual = spectrum(args.end, args.panels, args.order, args.pivots)
    print(f"residual trace {residual:.4e}, omitted spatial trace "
          f"{np.exp(-2*args.end)/2:.4e}", file=sys.stderr)
    for x in args.log_r:
        # Evaluate on the full factor, including guard eigenvalues.
        value = np.logaddexp(0, x + np.log(2 * ev[ev > 0])).sum() / 2
        print(f"log r {x:g}, -L {value:.15g}, cubic residual "
              f"{value-x**3/(12*np.pi**2):.12g}", file=sys.stderr)
    print("k,eigenvalue,log_inverse,count_minus_leading")
    for k, v in enumerate(ev[:args.count], 1):
        if v <= 0:
            raise ArithmeticError("requested eigenvalue unresolved")
        ell = -np.log(v)
        print(f"{k},{v:.16e},{ell:.15g},{k-ell**2/(2*np.pi**2):.15g}")


if __name__ == "__main__":
    main()
