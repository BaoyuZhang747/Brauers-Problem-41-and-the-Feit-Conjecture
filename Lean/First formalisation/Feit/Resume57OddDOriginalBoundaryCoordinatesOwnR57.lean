import Feit.AxiomGate
import Feit.OddDOriginalBoundaryCoordinatesR57

/-! First new-only audit of the original same-quotient volume boundary evaluation.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalBoundaryCoordinatesR57.spin,
      `Feit.OddDOriginalBoundaryCoordinatesR57.spin_injective,
      `Feit.OddDOriginalBoundaryCoordinatesR57.sign_ne_one,
      `Feit.OddDOriginalBoundaryCoordinatesR57.boundary_on_representative,
      `Feit.OddDOriginalBoundaryCoordinatesR57.original_centralizer_boundary] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalBoundaryCoordinatesR57
feit_report_type Feit.OddDOriginalBoundaryCoordinatesR57.spin
#print Feit.OddDOriginalBoundaryCoordinatesR57.spin
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalBoundaryCoordinatesR57.spin_injective
feit_report_type Feit.OddDOriginalBoundaryCoordinatesR57.spin_injective
#print Feit.OddDOriginalBoundaryCoordinatesR57.spin_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalBoundaryCoordinatesR57.sign_ne_one
feit_report_type Feit.OddDOriginalBoundaryCoordinatesR57.sign_ne_one
#print Feit.OddDOriginalBoundaryCoordinatesR57.sign_ne_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalBoundaryCoordinatesR57.boundary_on_representative
feit_report_type Feit.OddDOriginalBoundaryCoordinatesR57.boundary_on_representative
#print Feit.OddDOriginalBoundaryCoordinatesR57.boundary_on_representative
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalBoundaryCoordinatesR57.original_centralizer_boundary
feit_report_type Feit.OddDOriginalBoundaryCoordinatesR57.original_centralizer_boundary
#print Feit.OddDOriginalBoundaryCoordinatesR57.original_centralizer_boundary

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalBoundaryCoordinatesR57] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

