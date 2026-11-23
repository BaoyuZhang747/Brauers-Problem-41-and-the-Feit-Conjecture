import Feit.AxiomGate
import Feit.EvenDOriginalPrimitiveCharacterFactoryR54

/-! First new-only audit of the selected-y/l primitive factory join.
The raw constructors and original character-root theorem are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.EvenDOriginalPrimitiveOperatorContextR54.Geometry.raw,
      `Feit.EvenDOriginalPrimitiveOperatorContextR54.Context.input,
      `Feit.EvenDOriginalPrimitiveOperatorContextR54.original_character_from_primitive_geometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalPrimitiveCharacterFactoryR54
feit_report_type Feit.EvenDOriginalPrimitiveOperatorContextR54.Geometry
feit_report_type Feit.EvenDOriginalPrimitiveOperatorContextR54.Operators
feit_report_type Feit.EvenDOriginalPrimitiveOperatorContextR54.Context
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalPrimitiveOperatorContextR54.Geometry.raw
feit_report_type Feit.EvenDOriginalPrimitiveOperatorContextR54.Geometry.raw
#print Feit.EvenDOriginalPrimitiveOperatorContextR54.Geometry.raw
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalPrimitiveOperatorContextR54.Context.input
feit_report_type Feit.EvenDOriginalPrimitiveOperatorContextR54.Context.input
#print Feit.EvenDOriginalPrimitiveOperatorContextR54.Context.input
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalPrimitiveOperatorContextR54.original_character_from_primitive_geometry
feit_report_type Feit.EvenDOriginalPrimitiveOperatorContextR54.original_character_from_primitive_geometry
#print Feit.EvenDOriginalPrimitiveOperatorContextR54.original_character_from_primitive_geometry

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDOriginalPrimitiveCharacterFactoryR54
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
