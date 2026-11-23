import Feit.AxiomGate
import Feit.E8InvertedOriginalRawCaseFactoryR50

/-! New-only authentic original raw-case factory audit. The exact retained
source telescope is reused, with properness derived from the SAME nonempty
relative simple family. No previous pair, source factory or census audit is
replayed. Original source applicability remains separately reviewed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8InvertedOriginalRawCaseFactoryR50.original_raw_case] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalRawCaseFactoryR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalRawCaseFactoryR50.original_raw_case
feit_report_type Feit.E8InvertedOriginalRawCaseFactoryR50.original_raw_case
#print Feit.E8InvertedOriginalRawCaseFactoryR50.original_raw_case

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8InvertedOriginalRawCaseFactoryR50] do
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
