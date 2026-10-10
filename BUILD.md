# Standalone reproduction

Use the exact `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` together.
The original strict research receipts used Lean 4.30.0 and Mathlib
`c5ea00351c28e24afc9f0f84379aa41082b1188f`; they apply to their recorded
original source hashes. The separate module visibility port uses Lean
4.35.0-rc2 and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
`MIGRATION_PROVENANCE.json` identifies each input and output file.

With Elan/Lake available, from the project root:

```sh
lake exe cache get
lake build
lake build SharedResourceProofs
```

These are proof jobs. They populate artifacts only for the existing pins.
The last command also checks the two cubic helper modules outside the selected
Solution dependency closure. Challenge has eleven deliberate statement holes;
the strictly checked Solution and proof modules provide the proof evidence.
Do not use `lake update` to reproduce the recorded environment. Apply a local
time and memory limit appropriate to your platform. The historical research
commands used limits of 600 seconds for PublicationMain and 3600 seconds for
HomogeneousHurwitz. A timeout is a resource limit, not a mathematical result.

With Python 3 and pdflatex available:

```sh
python scripts/build_paper.py
```

This runs three isolated TeX passes, checks references and page overflow,
and writes `paper/main.pdf`. It leaves proof files, figures and historical
receipts untouched. Review the rendered pages after substantive edits.

The exact interval scripts use Python's standard library. From the root:

```sh
python anc/experiments/sharing_intervals.py
python anc/experiments/realization_diagnostic.py --output result.json
python anc/experiments/homogeneous_hurwitz_certificate.py --receipt result.json
python anc/experiments/exact_counterexample_audit.py
python anc/experiments/exact_middle_chetaev_audit.py
```

The first command regenerates its own rational receipt. The diagnostic's
`--input` accepts JSON rational module triples and positive shared rates.
The Hurwitz script computes exact integer polynomial identities. Its optional
`--emit-lean PATH` generates a separate proof source and is unnecessary for
reproducing the mathematical calculations; preserve the packaged proof body.
The counterexample audit checks the three exact stationary states and the
actual four-species Jacobians with rational arithmetic. These calculations
are separate from Lean kernel checks. The preserved outside-locus discovery
script performs a broader search; the bounded exact audit is sufficient for
the example in the manuscript.

The middle-equilibrium script uses only standard-library rational arithmetic.
It checks the original stationary equations and the exact integer identity
`J^T Q+Q J=2*487769384688 I`, with a positive initial direction. It writes
`anc/receipts/MIDDLE_CHETAEV_AUDIT.json`. This is the finite algebra component
of Appendix C's nonlinear exit proof. This experiment does not execute Lean;
the separate complete nonlinear proof and kernel acceptance are recorded in
verification/local-check.json.

There is one Lean proof tree, containing the complete selected dependency
closure; `anc/` contains scripts and evidence only. No Erdos repository scripts
or machine-specific virtual environment is required by this package.
