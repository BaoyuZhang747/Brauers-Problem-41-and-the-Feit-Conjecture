import Feit.AxiomGate
import Feit.B3ConnectedOriginalHeckeSplitR50

/-! First new-only audit of the original B1 x B2 Hecke assembly.
The literal Coxeter entries, positive common parameter and established
basis/absolute-simplicity inputs remain source applications. Limited direct
controls and bounded printed types do not replace those applications.
Serialized expression and complete module gates are exact. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3ConnectedOriginalHeckeSplitR50.original_tensor,
    `Feit.B3ConnectedOriginalHeckeSplitR50.original_positive_split] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalHeckeSplitR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeSplitR50.original_tensor
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeSplitR50.original_positive_split
feit_report_type Feit.B3ConnectedOriginalHeckeSplitR50.original_tensor
feit_report_type Feit.B3ConnectedOriginalHeckeSplitR50.original_positive_split
#print Feit.B3ConnectedOriginalHeckeSplitR50.original_tensor

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3ConnectedOriginalHeckeSplitR50] do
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
