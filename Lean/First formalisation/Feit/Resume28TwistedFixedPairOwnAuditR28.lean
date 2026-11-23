import Feit.AxiomGate
import Feit.CommutantNamedExistenceR28
import Feit.CyclicLeviFixedPairR28
import Feit.TwistedFixedPairR28

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CommutantNamedExistenceR28.responseInvPair
  unless declaration.toString == "Feit.CommutantNamedExistenceR28.responseInvPair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantNamedExistenceR28.responseInvPairSymm
  unless declaration.toString == "Feit.CommutantNamedExistenceR28.responseInvPairSymm" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantNamedExistenceR28.exists_named_extension
  unless declaration.toString == "Feit.CommutantNamedExistenceR28.exists_named_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicLeviFixedPairR28.exists_fixed_pair
  unless declaration.toString == "Feit.CyclicLeviFixedPairR28.exists_fixed_pair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TwistedFixedPairR28.fixed_pair
  unless declaration.toString == "Feit.TwistedFixedPairR28.fixed_pair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TwistedFixedPairR28.UnipotentCuspidalSupportSource
  unless declaration.toString == "Feit.TwistedFixedPairR28.UnipotentCuspidalSupportSource" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  match info with
  | .inductInfo _ => pure ()
  | _ => throwError "Expected exact inductive source interface"
  unless (info.value? (allowOpaque := true)).isNone do
    throwError "Inductive interface unexpectedly has a value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL_TYPE_ONLY {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueAbsent=true"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Inductive source interface type contains sorry"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.CommutantNamedExistenceR28, `Feit.CyclicLeviFixedPairR28, `Feit.TwistedFixedPairR28] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantNamedExistenceR28.responseInvPair
feit_report_type Feit.CommutantNamedExistenceR28.responseInvPair
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantNamedExistenceR28.responseInvPairSymm
feit_report_type Feit.CommutantNamedExistenceR28.responseInvPairSymm
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantNamedExistenceR28.exists_named_extension
feit_report_type Feit.CommutantNamedExistenceR28.exists_named_extension
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviFixedPairR28.exists_fixed_pair
feit_report_type Feit.CyclicLeviFixedPairR28.exists_fixed_pair
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedFixedPairR28.fixed_pair
feit_report_type Feit.TwistedFixedPairR28.fixed_pair
feit_report_type Feit.TwistedFixedPairR28.UnipotentCuspidalSupportSource
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TwistedFixedPairR28.UnipotentCuspidalSupportSource"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.TwistedFixedPairR28.UnipotentCuspidalSupportSource
run_cmd do
  logInfo "FEIT_BODY_END Feit.TwistedFixedPairR28.UnipotentCuspidalSupportSource"
feit_assert_only_standard_axioms Feit.CommutantNamedExistenceR28.responseInvPair
feit_assert_only_standard_axioms Feit.CommutantNamedExistenceR28.responseInvPairSymm
feit_assert_only_standard_axioms Feit.CommutantNamedExistenceR28.exists_named_extension
feit_assert_only_standard_axioms Feit.CyclicLeviFixedPairR28.exists_fixed_pair
feit_assert_only_standard_axioms Feit.TwistedFixedPairR28.fixed_pair
feit_assert_only_standard_axioms Feit.TwistedFixedPairR28.UnipotentCuspidalSupportSource
feit_assert_module_axioms Feit.CommutantNamedExistenceR28
feit_assert_module_axioms Feit.CyclicLeviFixedPairR28
feit_assert_module_axioms Feit.TwistedFixedPairR28
