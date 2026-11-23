import Feit.ConductorWidthMain
import Feit.ConductorWidthMinSharp
import Feit.ConductorWidthThresholdField
import Feit.ConductorWidthOddFinal
import Feit.ConductorWidthHyperplanes
import Feit.ConductorWidthMetabelian
import Feit.ConductorWidthQuasiprimitive
import Feit.ConductorWidthExamplesFields
import Feit.ConductorWidthGraphCharacter
import Feit.ConductorWidthFieldExample
import Feit.ConductorWidthSurveyUnitary
import Feit.ConductorWidthSmallPrimes

/-!
# Conductor-width paper: main results and explicit constructions

This is a coherent import entry point for the unconditional main results,
threshold rigidity, the metabelian realization, and the explicit numerical,
graph, and same-field examples. All mathematical premises of the construction
are proved in Lean. No literature-input axioms are used.

The main public endpoints are:
* `ConductorWidthTrace.universal_upper_bounds`;
* `ConductorWidthUnitary.primitive_sharpness` (Theorem A existence);
* `ConductorWidthUnitary.primitive_code_construction` (Theorem B);
* `ConductorWidthUnitary.unitary_lemma` (actual SU3 and graph extension);
* `ConductorWidthTrace.threshold_rigidity` and
  `ConductorWidthTrace.cyclic_threshold_field_criterion`;
* `ConductorWidth.Monomial.metabelian_realization`.

The separate `AuditTypes` modules compare expanded public statements against
the manuscript, and inspect transitive axioms. Their records are agent reviews
and Lean checks, not an assertion of human expert endorsement.

This entry point does not claim to certify the cited historical family
theorems or the Co2 character-table computation in the comparison section.
The separate original Thiel comparison deduction has its own actual-model
development and completion status; it is not replaced by a different model.
-/
