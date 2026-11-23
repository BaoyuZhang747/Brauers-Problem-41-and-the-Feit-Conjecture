import Feit.AxiomGate
import Feit.E8InvertedOriginalSupportDistinctR50

/-! New-only support distinction audit. Original same-Levi class, semisimple
rank and central/unipotent character dictionaries remain source applications.
The limited direct-conclusion controls do not establish those applications.
Printed reports may elide; stored types/values and the full module are checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8InvertedOriginalSupportDistinctR50.original_cusps_not_conjugate,
    `Feit.E8InvertedOriginalSupportDistinctR50.e6SupportNodes,
    `Feit.E8InvertedOriginalSupportDistinctR50.d5SupportNodes,
    `Feit.E8InvertedOriginalSupportDistinctR50.original_e6_support_injective,
    `Feit.E8InvertedOriginalSupportDistinctR50.original_d5_support_injective] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalSupportDistinctR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSupportDistinctR50.original_cusps_not_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSupportDistinctR50.original_e6_support_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSupportDistinctR50.original_d5_support_injective
feit_report_type Feit.E8InvertedOriginalSupportDistinctR50.original_cusps_not_conjugate
feit_report_type Feit.E8InvertedOriginalSupportDistinctR50.original_e6_support_injective
feit_report_type Feit.E8InvertedOriginalSupportDistinctR50.original_d5_support_injective
#print Feit.E8InvertedOriginalSupportDistinctR50.e6SupportNodes
#print Feit.E8InvertedOriginalSupportDistinctR50.d5SupportNodes

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8InvertedOriginalSupportDistinctR50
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
