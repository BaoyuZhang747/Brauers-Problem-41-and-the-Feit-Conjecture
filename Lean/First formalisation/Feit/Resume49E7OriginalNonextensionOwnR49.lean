import Feit.AxiomGate
import Feit.E7OrderSixNonextensionR49
import Feit.E7OrderSixOriginalNonextensionR49

/-! New-only mixed nonextension audit. Three serialized theorem values and
limited direct controls, two module gates/inventories and two bounded qualified
type reports. Exact retained private quotient helper is checked by its math
module and reused; original source applicability remains separate. No replay
of mixed-upper or earlier E7 audits; printed elisions remain qualified. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderSixNonextensionR49.no_fixed_extension,
    `Feit.E7OrderSixNonextensionR49.no_ambient_extension,
    `Feit.E7OrderSixOriginalNonextensionR49.original_mixed_nine_do_not_extend] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7OrderSixNonextensionR49
feit_assert_module_axioms Feit.E7OrderSixOriginalNonextensionR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixNonextensionR49.no_fixed_extension
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixNonextensionR49.no_ambient_extension
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNonextensionR49.original_mixed_nine_do_not_extend
feit_report_type Feit.E7OrderSixNonextensionR49.no_ambient_extension
feit_report_type Feit.E7OrderSixOriginalNonextensionR49.original_mixed_nine_do_not_extend

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixNonextensionR49,
    `Feit.E7OrderSixOriginalNonextensionR49] do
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
