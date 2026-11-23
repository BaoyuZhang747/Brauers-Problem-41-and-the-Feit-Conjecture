import Feit.AxiomGate
import Feit.E7A7OriginalTorusParameterR50

/-! First new-only audit of the literal A7 torus parameter.
Seven stored values (three coordinate definitions), one module gate/inventory,
four limited direct-conclusion controls and seven qualified20k type reports.
The same original torus/positive Frobenius/longest action dictionaries and
whole source application remain separate. No prior Frobenius or A7 audit
is replayed. Exact mathematical parent must be actual before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A7OriginalTorusParameterR50.twiceOmega2,
    `Feit.E7A7OriginalTorusParameterR50.twiceOmega7,
    `Feit.E7A7OriginalTorusParameterR50.halfDifference,
    `Feit.E7A7OriginalTorusParameterR50.original_coordinate_parity,
    `Feit.E7A7OriginalTorusParameterR50.original_coordinate_square,
    `Feit.E7A7OriginalTorusParameterR50.original_parameter_square_and_central_involution,
    `Feit.E7A7OriginalTorusParameterR50.original_both_frobenius_defects] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A7OriginalTorusParameterR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTorusParameterR50.original_coordinate_parity
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTorusParameterR50.original_coordinate_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTorusParameterR50.original_parameter_square_and_central_involution
feit_assert_no_direct_conclusion_hypothesis Feit.E7A7OriginalTorusParameterR50.original_both_frobenius_defects
feit_report_type Feit.E7A7OriginalTorusParameterR50.twiceOmega2
feit_report_type Feit.E7A7OriginalTorusParameterR50.twiceOmega7
feit_report_type Feit.E7A7OriginalTorusParameterR50.halfDifference
feit_report_type Feit.E7A7OriginalTorusParameterR50.original_coordinate_parity
feit_report_type Feit.E7A7OriginalTorusParameterR50.original_coordinate_square
feit_report_type Feit.E7A7OriginalTorusParameterR50.original_parameter_square_and_central_involution
feit_report_type Feit.E7A7OriginalTorusParameterR50.original_both_frobenius_defects

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A7OriginalTorusParameterR50] do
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
