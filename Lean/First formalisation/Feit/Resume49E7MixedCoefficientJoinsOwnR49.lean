import Feit.AxiomGate
import Feit.E7MixedOriginalQuotientSquareR49
import Feit.E7MixedOriginalClosureRootsR49
import Feit.E7MixedOriginalGivenPhaseR49

/-! New-only audit of the literal quotient square, coefficient-root transport,
and same-j-before-geometry Galois connection. Three new modules only.
Final same-object composition and cited geometry qualifications remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalQuotientSquareR49.fieldCoordinate,
      `Feit.E7MixedOriginalQuotientSquareR49.fieldCoordinate_generator,
      `Feit.E7MixedOriginalQuotientSquareR49.original_quotient_square,
      `Feit.E7MixedOriginalClosureRootsR49.root,
      `Feit.E7MixedOriginalClosureRootsR49.complex_image,
      `Feit.E7MixedOriginalClosureRootsR49.root_primitive,
      `Feit.E7MixedOriginalClosureRootsR49.root_period,
      `Feit.E7MixedOriginalClosureRootsR49.eta_negative,
      `Feit.E7MixedOriginalClosureRootsR49.phase_power,
      `Feit.E7MixedOriginalGivenPhaseR49.original_given_phase_returns] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalQuotientSquareR49
feit_assert_module_axioms Feit.E7MixedOriginalClosureRootsR49
feit_assert_module_axioms Feit.E7MixedOriginalGivenPhaseR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientSquareR49.fieldCoordinate_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientSquareR49.original_quotient_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalClosureRootsR49.complex_image
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalClosureRootsR49.root_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalClosureRootsR49.root_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalClosureRootsR49.eta_negative
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalClosureRootsR49.phase_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalGivenPhaseR49.original_given_phase_returns
feit_report_type Feit.E7MixedOriginalQuotientSquareR49.original_quotient_square
feit_report_type Feit.E7MixedOriginalClosureRootsR49.phase_power
feit_report_type Feit.E7MixedOriginalGivenPhaseR49.original_given_phase_returns

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalQuotientSquareR49, `Feit.E7MixedOriginalClosureRootsR49, `Feit.E7MixedOriginalGivenPhaseR49] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
