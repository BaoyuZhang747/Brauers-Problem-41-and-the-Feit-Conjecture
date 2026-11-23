# First formalisation

Lean source development for the proof of Feit's conjecture, preserved at the R69
checkpoint in the 4 November 2026 handover. This folder contains the 11,261
source files of the canonical FeitLean project.

## Entry points and scope

`Feit.lean` is the round-08 audit entry point.
`Feit/OriginalSourceReductionR51.lean` records the conditional global reduction.
The files retain their explicit hypotheses, source conditions and dependencies.
Use the stated hypotheses of each theorem when interpreting the formal results.

## Dependencies

- Lean `leanprover/lean4:v4.33.1`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Other external dependencies are pinned in `lake-manifest.json`.

For portability, the Mathlib dependency in the two Lake configuration files was
changed from its historical local checkout path to the same public Git revision.
The original configurations and original source hashes are retained under
`provenance/`. Selected documentation comments and diagnostic message text were
reworded for this source edition. Proof statements, hypotheses and executable
logic are unchanged. `UPLOAD-SHA256.json` records the files in this edition.
No new Lean build or proof verification was run for this upload.

Compiled caches, external dependency checkouts, coordination records and copies
of published reference books are not bundled. Existing source notices are
preserved; no new licence is assigned to the original proof sources.
