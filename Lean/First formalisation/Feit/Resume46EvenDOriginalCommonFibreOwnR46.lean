import Feit.AxiomGate
import Feit.EvenDOriginalCommonFibreTransportR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! One new original common-fibre transport module only. Five serialized
expression/axiom checks, three proposition controls and two qualified type
reports. Two group equivalences are data and excluded from the proposition
heuristic. Source applicability and same-Levi alignment remain separate;
no prior successful audit is replayed. Printed deep terms may be elided. -/

run_cmd do
  for declaration in #[`Feit.EvenDOriginalCommonFibreTransportR46.original_lower_preimage, `Feit.EvenDOriginalCommonFibreTransportR46.normalEquiv, `Feit.EvenDOriginalCommonFibreTransportR46.fibreEquiv, `Feit.EvenDOriginalCommonFibreTransportR46.normal_product, `Feit.EvenDOriginalCommonFibreTransportR46.exists_original_preimage_virtual] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalCommonFibreTransportR46
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonFibreTransportR46.original_lower_preimage
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonFibreTransportR46.normal_product
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonFibreTransportR46.exists_original_preimage_virtual
feit_report_type Feit.EvenDOriginalCommonFibreTransportR46.original_lower_preimage
feit_report_type Feit.EvenDOriginalCommonFibreTransportR46.exists_original_preimage_virtual

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalCommonFibreTransportR46] do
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
