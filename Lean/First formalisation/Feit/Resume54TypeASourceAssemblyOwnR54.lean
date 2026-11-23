import Feit.AxiomGate
import Feit.TypeALinearSourceAssemblyR54
import Feit.TypeAUnitarySourceAssemblyR54

/-! First new-only source/actual-cover assembly audit. Four stored theorem
values/types and four direct-conclusion controls; both complete inventories.
Retained R46 ancestors are imported, never recompiled or re-audited here.
The large source-input telescopes may incur printer elisions, which must be
recorded explicitly in the actual output review rather than hidden. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TypeALinearSourceAssemblyR54.original_source_condition,
      `Feit.TypeALinearSourceAssemblyR54.original_has_source,
      `Feit.TypeAUnitarySourceAssemblyR54.original_source_condition,
      `Feit.TypeAUnitarySourceAssemblyR54.original_has_source] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TypeALinearSourceAssemblyR54
feit_assert_module_axioms Feit.TypeAUnitarySourceAssemblyR54
feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearSourceAssemblyR54.original_source_condition
feit_report_type Feit.TypeALinearSourceAssemblyR54.original_source_condition
#print Feit.TypeALinearSourceAssemblyR54.original_source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearSourceAssemblyR54.original_has_source
feit_report_type Feit.TypeALinearSourceAssemblyR54.original_has_source
#print Feit.TypeALinearSourceAssemblyR54.original_has_source
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitarySourceAssemblyR54.original_source_condition
feit_report_type Feit.TypeAUnitarySourceAssemblyR54.original_source_condition
#print Feit.TypeAUnitarySourceAssemblyR54.original_source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitarySourceAssemblyR54.original_has_source
feit_report_type Feit.TypeAUnitarySourceAssemblyR54.original_has_source
#print Feit.TypeAUnitarySourceAssemblyR54.original_has_source

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TypeALinearSourceAssemblyR54, `Feit.TypeAUnitarySourceAssemblyR54] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains placeholder: {declaration}"
