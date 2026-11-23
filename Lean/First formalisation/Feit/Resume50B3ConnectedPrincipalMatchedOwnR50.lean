import Feit.AxiomGate
import Feit.B3ConnectedOriginalPrincipalMatchedR50

/-! First new-only audit of the same original principal matched consumer.
The literal Spin/spinor-kernel restriction and actor map, Borel cover and
properness, original Hecke occurrence and precise Brauer applications remain
source obligations. Limited direct controls and bounded type reports do not
replace them. Earlier upper/model/Hecke audits are reused without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  let declaration := `Feit.B3ConnectedOriginalPrincipalMatchedR50.original_principal_matched
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
    throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalPrincipalMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalPrincipalMatchedR50.original_principal_matched
feit_report_type Feit.B3ConnectedOriginalPrincipalMatchedR50.original_principal_matched

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.B3ConnectedOriginalPrincipalMatchedR50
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
