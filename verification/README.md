# Verification record

The standalone release package was updated for Lean 4.35.0 module mode and
Palomar Comparator verification on 8 December 2026 (including the Kolmogorov
0–1 exact deterministic constant upgrade in `ExactConstant.lean`).

## Standalone build

`lake build` completed successfully: **9,168 jobs**. All 115 proof modules in
the `Solution.lean` closure compile with zero errors and zero `sorry`
(`Challenge.lean` carries deliberate `by sorry` placeholders for Comparator,
matched by unconditional proofs in `Solution.lean`).

- Lean: `leanprover/lean4:v4.35.0`.
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Local source package: **120 Lean module files, 28,312 lines** (`Challenge.lean`,
  `Solution.lean`, `Audit.lean`, `Erdos.lean`, `Erdos/Problem524.lean`, and the
  115-module minimal closure of `Erdos.Problem524.Final`: 52 in `Problem524`,
  28 in `Problem1144`, 34 in `Problem520`, 1 in `Shared`). Zero prime number
  theorem, sieve, or third-party Lean ports are included.
- All 120 entries in [source-snapshot.sha256](source-snapshot.sha256) passed
  SHA-256 verification against the source package that was built.

## Actual endpoint audit

[axiom-audit.txt](axiom-audit.txt) is the unedited output of
`lake env lean Audit.lean` in the standalone package. Lean exited successfully,
and `scripts/check_axioms.py` accepted the report. All eleven public endpoints
(`cauchyDetUpper`, `finiteGaussSmallBallThetaOne`, `erdos524_upperEnvelope`,
`erdos524_theta1_bounds`, `erdos524_theta1_liminf`, `erdos524_theta1`,
`erdos524_theta1_exact_liminf`, `erdos524_exactConstant`,
`erdos524_lowerEnvelope_bounds`, `erdos524_lowerEnvelope`, and `erdos524`)
depend on exactly:

```text
[propext, Classical.choice, Quot.sound]
```

## Reproduce

From the repository root, with Git, Elan, and Python 3 installed:

```sh
sha256sum --check verification/source-snapshot.sha256
lake exe cache get
lake build
lake env lean Audit.lean | tee axiom-audit.txt
python3 scripts/check_axioms.py axiom-audit.txt
```

On macOS, use `shasum -a 256 -c verification/source-snapshot.sha256` for the
first command.

Key source hashes:
- `Challenge.lean`: `cf9dfa6fb69e9889f1f9b3afe90c0a7b0455247a641dce75a716841232607b70`
- `Erdos/Problem524/Final.lean`: `556756764d3c51bfe3e7f079e52f1b4c467839f90ad51ba0fbdaf4fe7ed0a2b4`
- `Erdos/Problem524/ExactConstant.lean`: `c726c261e8a29a39d86ca3ea41c24e0b32a5e16b3e04421e952a522c8f952e56`
