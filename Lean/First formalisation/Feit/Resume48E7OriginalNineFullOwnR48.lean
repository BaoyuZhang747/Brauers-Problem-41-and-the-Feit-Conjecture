import Feit.AxiomGate
import Feit.E7OrderSixOriginalLowerGeometryR48
import Feit.E7OrderSixOriginalLowerTransportR48
import Feit.E7OrderSixOriginalNineMatchedR48
import Feit.E7OrderSixOriginalFullActorR48
import Feit.E7OrderSixOriginalNineFullR48

/-! New-only actual faithful-nine source joins and full-actor return.
Ten selected values include two structural coordinate definitions. Eight
limited direct controls, five module gates/inventories and five bounded
qualified type reports. No earlier proof or audit replay. Source geometry,
parent central-character formula and printed elisions remain qualified. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderSixOriginalLowerGeometryR48.normalEquiv,
    `Feit.E7OrderSixOriginalLowerGeometryR48.normalMap_range,
    `Feit.E7OrderSixOriginalLowerGeometryR48.original_lower_proper,
    `Feit.E7OrderSixOriginalLowerGeometryR48.original_centralizer_in_lower,
    `Feit.E7OrderSixOriginalLowerTransportR48.lineOnRange,
    `Feit.E7OrderSixOriginalLowerTransportR48.original_lower_on_image,
    `Feit.E7OrderSixOriginalNineMatchedR48.original_faithful_nine_matched_on_regular_ambient,
    `Feit.E7OrderSixOriginalFullActorR48.original_action_top,
    `Feit.E7OrderSixOriginalFullActorR48.original_full_stabilizer,
    `Feit.E7OrderSixOriginalNineFullR48.original_faithful_nine_full_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalLowerGeometryR48
feit_assert_module_axioms Feit.E7OrderSixOriginalLowerTransportR48
feit_assert_module_axioms Feit.E7OrderSixOriginalNineMatchedR48
feit_assert_module_axioms Feit.E7OrderSixOriginalFullActorR48
feit_assert_module_axioms Feit.E7OrderSixOriginalNineFullR48
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerGeometryR48.normalMap_range
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerGeometryR48.original_lower_proper
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerGeometryR48.original_centralizer_in_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerTransportR48.original_lower_on_image
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNineMatchedR48.original_faithful_nine_matched_on_regular_ambient
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFullActorR48.original_action_top
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFullActorR48.original_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNineFullR48.original_faithful_nine_full_stabilizer
feit_report_type Feit.E7OrderSixOriginalLowerGeometryR48.original_centralizer_in_lower
feit_report_type Feit.E7OrderSixOriginalLowerTransportR48.original_lower_on_image
feit_report_type Feit.E7OrderSixOriginalNineMatchedR48.original_faithful_nine_matched_on_regular_ambient
feit_report_type Feit.E7OrderSixOriginalFullActorR48.original_full_stabilizer
feit_report_type Feit.E7OrderSixOriginalNineFullR48.original_faithful_nine_full_stabilizer

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixOriginalLowerGeometryR48,
    `Feit.E7OrderSixOriginalLowerTransportR48,
    `Feit.E7OrderSixOriginalNineMatchedR48,
    `Feit.E7OrderSixOriginalFullActorR48,
    `Feit.E7OrderSixOriginalNineFullR48] do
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
