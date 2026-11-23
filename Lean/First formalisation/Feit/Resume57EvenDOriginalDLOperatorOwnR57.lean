import Feit.AxiomGate
import Feit.EvenDOriginalDLOperatorR57

/-! First audit of the SAME original operator input constructor. All public values and the primitive point dictionary are printed; full stored inventory includes private transport/normalizer helpers and generated declarations. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDOriginalDLOperatorR57.varyingInput,
      `Feit.EvenDOriginalDLOperatorR57.varying,
      `Feit.EvenDOriginalDLOperatorR57.varying_ordinary,
      `Feit.EvenDOriginalDLOperatorR57.originalBase,
      `Feit.EvenDOriginalDLOperatorR57.originalVarying,
      `Feit.EvenDOriginalDLOperatorR57.originalVarying_upper,
      `Feit.EvenDOriginalDLOperatorR57.originalVarying_lower,
      `Feit.EvenDOriginalDLOperatorR57.originalInduction,
      `Feit.EvenDOriginalDLOperatorR57.operatorInput] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalDLOperatorR57
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.varyingInput
feit_report_type Feit.EvenDOriginalDLOperatorR57.varyingInput
#print Feit.EvenDOriginalDLOperatorR57.varyingInput
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.varying
feit_report_type Feit.EvenDOriginalDLOperatorR57.varying
#print Feit.EvenDOriginalDLOperatorR57.varying
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.varying_ordinary
feit_report_type Feit.EvenDOriginalDLOperatorR57.varying_ordinary
#print Feit.EvenDOriginalDLOperatorR57.varying_ordinary
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.originalBase
feit_report_type Feit.EvenDOriginalDLOperatorR57.originalBase
#print Feit.EvenDOriginalDLOperatorR57.originalBase
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.originalVarying
feit_report_type Feit.EvenDOriginalDLOperatorR57.originalVarying
#print Feit.EvenDOriginalDLOperatorR57.originalVarying
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.originalVarying_upper
feit_report_type Feit.EvenDOriginalDLOperatorR57.originalVarying_upper
#print Feit.EvenDOriginalDLOperatorR57.originalVarying_upper
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.originalVarying_lower
feit_report_type Feit.EvenDOriginalDLOperatorR57.originalVarying_lower
#print Feit.EvenDOriginalDLOperatorR57.originalVarying_lower
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.originalInduction
feit_report_type Feit.EvenDOriginalDLOperatorR57.originalInduction
#print Feit.EvenDOriginalDLOperatorR57.originalInduction
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalDLOperatorR57.operatorInput
feit_report_type Feit.EvenDOriginalDLOperatorR57.operatorInput
#print Feit.EvenDOriginalDLOperatorR57.operatorInput
feit_report_type Feit.EvenDOriginalDLOperatorR57.PointDictionary
feit_report_type Feit.EvenDOriginalDLOperatorR57.PointDictionary.mk
#print Feit.EvenDOriginalDLOperatorR57.PointDictionary

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDOriginalDLOperatorR57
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
