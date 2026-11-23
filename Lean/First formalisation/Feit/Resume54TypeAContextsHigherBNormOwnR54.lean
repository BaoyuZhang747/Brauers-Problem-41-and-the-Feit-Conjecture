import Feit.AxiomGate
import Feit.TypeALinearSourceContextR54
import Feit.TypeAUnitarySourceContextR54
import Feit.HigherBPairedSwappedNormLiftR54

/-! First new-only audit of two raw Context wrappers and the original B12 norm bridge.
Seven selected theorem values/types are checked. Both Context types are printed;
all three new-module inventories check every generated type and stored value.
The internal hSource interpretation data and any display elisions stay explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TypeALinearSourceContextR54.source_condition,
      `Feit.TypeALinearSourceContextR54.has_source,
      `Feit.TypeAUnitarySourceContextR54.source_condition,
      `Feit.TypeAUnitarySourceContextR54.has_source,
      `Feit.HigherBPairedSwappedNormLiftR54.normProduct_eq,
      `Feit.HigherBPairedSwappedNormLiftR54.basePair_pow,
      `Feit.HigherBPairedSwappedNormLiftR54.exists_original_lift] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.TypeALinearSourceContextR54
feit_assert_module_axioms Feit.TypeAUnitarySourceContextR54
feit_assert_module_axioms Feit.HigherBPairedSwappedNormLiftR54
feit_report_type Feit.TypeALinearSourceContextR54.Context
#print Feit.TypeALinearSourceContextR54.Context
feit_report_type Feit.TypeAUnitarySourceContextR54.Context
#print Feit.TypeAUnitarySourceContextR54.Context
feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearSourceContextR54.source_condition
feit_report_type Feit.TypeALinearSourceContextR54.source_condition
#print Feit.TypeALinearSourceContextR54.source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearSourceContextR54.has_source
feit_report_type Feit.TypeALinearSourceContextR54.has_source
#print Feit.TypeALinearSourceContextR54.has_source
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitarySourceContextR54.source_condition
feit_report_type Feit.TypeAUnitarySourceContextR54.source_condition
#print Feit.TypeAUnitarySourceContextR54.source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitarySourceContextR54.has_source
feit_report_type Feit.TypeAUnitarySourceContextR54.has_source
#print Feit.TypeAUnitarySourceContextR54.has_source
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedSwappedNormLiftR54.normProduct_eq
feit_report_type Feit.HigherBPairedSwappedNormLiftR54.normProduct_eq
#print Feit.HigherBPairedSwappedNormLiftR54.normProduct_eq
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedSwappedNormLiftR54.basePair_pow
feit_report_type Feit.HigherBPairedSwappedNormLiftR54.basePair_pow
#print Feit.HigherBPairedSwappedNormLiftR54.basePair_pow
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedSwappedNormLiftR54.exists_original_lift
feit_report_type Feit.HigherBPairedSwappedNormLiftR54.exists_original_lift
#print Feit.HigherBPairedSwappedNormLiftR54.exists_original_lift

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TypeALinearSourceContextR54, `Feit.TypeAUnitarySourceContextR54, `Feit.HigherBPairedSwappedNormLiftR54] do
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
