import Feit.AxiomGate
import Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50

/-! First audit of the canonical-family occurrence correction only.
Canonical rationality and field fixation transfer to each HC-compatible
character by equality within the same rational series. The original source
application and rank-two intermediate supplier remain separately required.
Previous family, Borel, branch and upper audits are reused without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  let declarations : Array Name := #[
    `Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50.original_family_matched]
  for declaration in declarations do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50.original_family_matched
feit_report_type Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50.original_family_matched

run_cmd do
  let environment ← getEnv
  let modules : Array Name := #[`Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50]
  for moduleName in modules do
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
