# Third-party notices

## Shared Erdős #520 and #1144 probability modules

The modules under `Erdos/Problem520/`, `Erdos/Problem1144/`, and `Erdos/Shared/`
are the minimal probability and Gaussian-comparison subset imported by the
Erdős #524 proof (Rademacher concentration, Gaussian linear combinations and
maxima, Gaussian smoothing, block independence, and Gaussian walk tails). The
associated public repositories are <https://github.com/saasom/Erdos520> and
<https://github.com/saasom/Erdos1144>, authored by Sigurd Høystad and released
under Apache License 2.0. No prime number theorem, sieve, or external third-party
Lean ports are included in this package.

Exact packaged source versions are recorded in
`verification/source-snapshot.sha256`.

## Lean and Mathlib

Lean, Mathlib, and their transitive package dependencies are fetched at the
revisions recorded in `lake-manifest.json`. They retain their respective
upstream licenses and copyright notices.
