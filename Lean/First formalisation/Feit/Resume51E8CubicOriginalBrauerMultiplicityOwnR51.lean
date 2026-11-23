import Feit.AxiomGate
import Feit.E8CubicOriginalBrauerMultiplicityR51

/-! First audit of the new single-return cubic multiplicity consumer only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8CubicOriginalBrauerMultiplicityR51.weightStabilizer,
    `Feit.E8CubicOriginalBrauerMultiplicityR51.cubic_line_trivial_of_actual_multiplicity,
    `Feit.FiniteCyclotomicRealisation.original_cubic_return_trivial_of_brauer_multiplicity] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalBrauerMultiplicityR51
feit_report_type Feit.E8CubicOriginalBrauerMultiplicityR51.weightStabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalBrauerMultiplicityR51.cubic_line_trivial_of_actual_multiplicity
feit_report_type Feit.E8CubicOriginalBrauerMultiplicityR51.cubic_line_trivial_of_actual_multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.FiniteCyclotomicRealisation.original_cubic_return_trivial_of_brauer_multiplicity
feit_report_type Feit.FiniteCyclotomicRealisation.original_cubic_return_trivial_of_brauer_multiplicity

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalBrauerMultiplicityR51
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
