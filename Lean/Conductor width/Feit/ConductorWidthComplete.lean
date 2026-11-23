import Feit.ConductorWidthCertificate
import Feit.ConductorWidthCodeDual
import Feit.ConductorWidthThresholdMissed
import Feit.ConductorWidthThielFinal

/-!
# Conductor-width results: complete mathematical entry point

This file combines the accepted main construction and its supplementary
conclusions in one import closure. It adds the represented-code duality,
the exact range of missed full prime powers in the threshold case, and the
original Thiel matrix-character comparison to `ConductorWidthCertificate`.

The new conclusions use actual finite groups, ordinary irreducible characters,
character fields, and conductor minima. They do not assume results from the
references as axioms. The separate public-type and transitive-axiom audits
remain evidence about their exact mathematical scope.

The historical family theorems and the Co2 character-table comparison in the
survey remain cited context. This entry point neither proves those statements
nor identifies the constructed SU3 character with every published table label.
-/
