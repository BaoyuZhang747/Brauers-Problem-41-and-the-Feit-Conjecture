import Feit.AxiomGate
import Feit.TwistedHarishChandraCommutantR28

open Lean Meta Elab Command
set_option pp.maxSteps 10000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.TwistedHarishChandraCommutantR28.minimum_spec
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.minimum_spec" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.minimum_fixed
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.minimum_fixed" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.lift_mem_fixed
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.lift_mem_fixed" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.representative_fixed
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.representative_fixed" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.generator_commutes
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.generator_commutes" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.commutes
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.commutes" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.CosetMinimumSource
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.CosetMinimumSource" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.minimum
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.minimum" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.representative
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.representative" do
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
  let declaration := `Feit.TwistedHarishChandraCommutantR28.SupportPresentation
  unless declaration.toString == "Feit.TwistedHarishChandraCommutantR28.SupportPresentation" do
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
  for moduleName in #[`Feit.TwistedHarishChandraCommutantR28] do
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
run_cmd do
  unless !(← getEnv).contains `Feit.TwistedHarishChandraCommutantR28.fixed_point_commutes do
    throwError "Excluded endpoint unexpectedly exported"
  logInfo "FEIT_EXCLUDED_ENDPOINT_ABSENT Feit.TwistedHarishChandraCommutantR28.fixed_point_commutes"
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedHarishChandraCommutantR28.minimum_spec
feit_report_type Feit.TwistedHarishChandraCommutantR28.minimum_spec
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedHarishChandraCommutantR28.minimum_fixed
feit_report_type Feit.TwistedHarishChandraCommutantR28.minimum_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedHarishChandraCommutantR28.lift_mem_fixed
feit_report_type Feit.TwistedHarishChandraCommutantR28.lift_mem_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedHarishChandraCommutantR28.representative_fixed
feit_report_type Feit.TwistedHarishChandraCommutantR28.representative_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedHarishChandraCommutantR28.generator_commutes
feit_report_type Feit.TwistedHarishChandraCommutantR28.generator_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedHarishChandraCommutantR28.commutes
feit_report_type Feit.TwistedHarishChandraCommutantR28.commutes
feit_report_type Feit.TwistedHarishChandraCommutantR28.CosetMinimumSource
feit_report_type Feit.TwistedHarishChandraCommutantR28.minimum
feit_report_type Feit.TwistedHarishChandraCommutantR28.representative
feit_report_type Feit.TwistedHarishChandraCommutantR28.SupportPresentation
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TwistedHarishChandraCommutantR28.CosetMinimumSource"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.TwistedHarishChandraCommutantR28.CosetMinimumSource
run_cmd do
  logInfo "FEIT_BODY_END Feit.TwistedHarishChandraCommutantR28.CosetMinimumSource"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TwistedHarishChandraCommutantR28.minimum"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.TwistedHarishChandraCommutantR28.minimum
run_cmd do
  logInfo "FEIT_BODY_END Feit.TwistedHarishChandraCommutantR28.minimum"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TwistedHarishChandraCommutantR28.representative"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.TwistedHarishChandraCommutantR28.representative
run_cmd do
  logInfo "FEIT_BODY_END Feit.TwistedHarishChandraCommutantR28.representative"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TwistedHarishChandraCommutantR28.SupportPresentation"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.TwistedHarishChandraCommutantR28.SupportPresentation
run_cmd do
  logInfo "FEIT_BODY_END Feit.TwistedHarishChandraCommutantR28.SupportPresentation"
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.minimum_spec
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.minimum_fixed
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.lift_mem_fixed
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.representative_fixed
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.generator_commutes
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.commutes
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.CosetMinimumSource
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.minimum
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.representative
feit_assert_only_standard_axioms Feit.TwistedHarishChandraCommutantR28.SupportPresentation
feit_assert_module_axioms Feit.TwistedHarishChandraCommutantR28
