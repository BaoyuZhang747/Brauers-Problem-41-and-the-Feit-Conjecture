import Feit.AxiomGate
import Feit.B3ConnectedOriginalHLNormalizationR50

/-! First focused audit of the four exact connected B3 normalization scalars.
The original HL and rank-one source applications remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
run_cmd do
  for declaration in #[`Feit.B3ConnectedOriginalHLNormalizationR50.sqrt_first,
    `Feit.B3ConnectedOriginalHLNormalizationR50.sqrt_simple,
    `Feit.B3ConnectedOriginalHLNormalizationR50.original_first_signed_scale,
    `Feit.B3ConnectedOriginalHLNormalizationR50.original_simple_signed_scale] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalHLNormalizationR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLNormalizationR50.sqrt_first
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLNormalizationR50.sqrt_simple
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLNormalizationR50.original_first_signed_scale
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLNormalizationR50.original_simple_signed_scale
feit_report_type Feit.B3ConnectedOriginalHLNormalizationR50.sqrt_first
feit_report_type Feit.B3ConnectedOriginalHLNormalizationR50.sqrt_simple
feit_report_type Feit.B3ConnectedOriginalHLNormalizationR50.original_first_signed_scale
feit_report_type Feit.B3ConnectedOriginalHLNormalizationR50.original_simple_signed_scale

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.B3ConnectedOriginalHLNormalizationR50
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
