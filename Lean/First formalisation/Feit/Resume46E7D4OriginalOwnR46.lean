import Feit.AxiomGate
import Feit.E7D4OriginalMovedMatchedR45
import Feit.E7D4OriginalBranchCensusR46
import Feit.E7D4OriginalFamilyInputsR46
import Feit.E7D4OriginalAllPairedR46
import Feit.E7D4OriginalSingleRestrictionsR46
import Feit.E7D4OriginalAllSingleR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Six newly checked original D4 connection modules only. Eight selected
serialized checks, six limited direct-premise controls, four qualified
public type reports and six inventories. Source-record forwarding is not
independent mathematical progress. Original geometry and Jordan/CE source
applicability, and the regular/adjoint complementary-series identification,
remain separate from these syntactic checks. No old audit is replayed. -/

run_cmd do
  for declaration in #[`Feit.E7D4OriginalMovedMatchedR45.original_moved_matched,
      `Feit.E7D4OriginalBranchCensusR46.original_eighty_eighteen,
      `Feit.E7D4OriginalFamilyInputsR46.FamilySource.componentSource,
      `Feit.E7D4OriginalFamilyInputsR46.FamilySource.original_split_paired40,
      `Feit.E7D4OriginalFamilyInputsR46.FamilySource.original_twisted_paired40,
      `Feit.E7D4OriginalAllPairedR46.original_all80,
      `Feit.E7D4OriginalSingleRestrictionsR46.original_inflated18,
      `Feit.E7D4OriginalAllSingleR46.original_all18] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7D4OriginalMovedMatchedR45
feit_assert_module_axioms Feit.E7D4OriginalBranchCensusR46
feit_assert_module_axioms Feit.E7D4OriginalFamilyInputsR46
feit_assert_module_axioms Feit.E7D4OriginalAllPairedR46
feit_assert_module_axioms Feit.E7D4OriginalSingleRestrictionsR46
feit_assert_module_axioms Feit.E7D4OriginalAllSingleR46

feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalMovedMatchedR45.original_moved_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalBranchCensusR46.original_eighty_eighteen
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalFamilyInputsR46.FamilySource.original_twisted_paired40
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalAllPairedR46.original_all80
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalSingleRestrictionsR46.original_inflated18
feit_assert_no_direct_conclusion_hypothesis Feit.E7D4OriginalAllSingleR46.original_all18

feit_report_type Feit.E7D4OriginalMovedMatchedR45.original_moved_matched
feit_report_type Feit.E7D4OriginalBranchCensusR46.original_eighty_eighteen
feit_report_type Feit.E7D4OriginalAllPairedR46.original_all80
feit_report_type Feit.E7D4OriginalAllSingleR46.original_all18

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7D4OriginalMovedMatchedR45,
      `Feit.E7D4OriginalBranchCensusR46,
      `Feit.E7D4OriginalFamilyInputsR46,
      `Feit.E7D4OriginalAllPairedR46,
      `Feit.E7D4OriginalSingleRestrictionsR46,
      `Feit.E7D4OriginalAllSingleR46] do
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
