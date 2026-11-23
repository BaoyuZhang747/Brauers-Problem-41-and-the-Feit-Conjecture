# Conductor width

Lean sources for the **unconditional conductor-width results of subsection 14.2**,
under their stated mathematical hypotheses. This is the 1,012-source delivery
from the 14 November 2026 conductor-width transfer package.

The entry modules are:

- `Feit.ConductorWidthComplete`
- `Feit.ConductorWidthPrimitiveLemma`
- `Feit.ConductorWidthDPAlignAudit`

`SECTION14-THEOREM-LEAN-INDEX-V2.txt` gives the source package's alignment to
Theorem 14.12 through Proposition 14.22. The proof of the primitive unitary
result uses the Heisenberg-Weil construction. The separate conditional
Conjecture E development is not included here.

## Dependencies and verification scope

Lean is pinned to `leanprover/lean4:v4.33.1`, and Mathlib to commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The Lake lockfile pins the remaining
external dependencies. All proof sources and these configuration files are
unchanged from the source delivery.

The original delivery records compilation of all 1,012 sources and Lean-kernel
and independent Nanoda checks of 49 selected public roots and their dependencies,
with the axiom whitelist `propext`, `Classical.choice`, and `Quot.sound`.
Those historical checks do not assert that every auxiliary theorem in every file
is unconditional, or that every manuscript statement has been independently
matched to Lean. No new build or proof verification was run for this upload.

The original verification scope is preserved in
`provenance/ORIGINAL-DELIVERY-README.txt`. Its receipt paths and those in
`SOURCE-INVENTORY.json` refer to the original delivery's evidence, which is not
bundled in this source-only edition. Compiled caches and external dependencies
are likewise not bundled. Existing source notices and the Mathlib licence are
preserved; no new licence is assigned to original proof sources.
