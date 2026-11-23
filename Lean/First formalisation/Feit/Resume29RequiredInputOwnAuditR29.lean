import Feit.AxiomGate
import Feit.CarterAssociatedSourceSupportInputR28
import Feit.CarterCanonicalSourceNormalizationInputR28
import Feit.CyclotomicVirtualTraceComparisonInputR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CarterAssociatedSourceSupportInputR28.induced
  unless declaration.toString == "Feit.CarterAssociatedSourceSupportInputR28.induced" do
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
  let declaration := `Feit.CarterAssociatedSourceSupportInputR28.SupportedBetween
  unless declaration.toString == "Feit.CarterAssociatedSourceSupportInputR28.SupportedBetween" do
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
  let declaration := `Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput
  unless declaration.toString == "Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput" do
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
  let declaration := `Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalSourceAt
  unless declaration.toString == "Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalSourceAt" do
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
  let declaration := `Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalWallNormalization
  unless declaration.toString == "Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalWallNormalization" do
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
  let declaration := `Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalLongestNormalization
  unless declaration.toString == "Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalLongestNormalization" do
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
  let declaration := `Feit.CyclotomicVirtualTraceComparisonInputR29.Input
  unless declaration.toString == "Feit.CyclotomicVirtualTraceComparisonInputR29.Input" do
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
  let environment ← getEnv
  for moduleName in #[`Feit.CarterAssociatedSourceSupportInputR28, `Feit.CarterCanonicalSourceNormalizationInputR28, `Feit.CyclotomicVirtualTraceComparisonInputR29] do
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
feit_report_type Feit.CarterAssociatedSourceSupportInputR28.induced
feit_report_type Feit.CarterAssociatedSourceSupportInputR28.SupportedBetween
feit_report_type Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput
feit_report_type Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalSourceAt
feit_report_type Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalWallNormalization
feit_report_type Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalLongestNormalization
feit_report_type Feit.CyclotomicVirtualTraceComparisonInputR29.Input
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterAssociatedSourceSupportInputR28.induced"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterAssociatedSourceSupportInputR28.induced
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterAssociatedSourceSupportInputR28.induced"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterAssociatedSourceSupportInputR28.SupportedBetween"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterAssociatedSourceSupportInputR28.SupportedBetween
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterAssociatedSourceSupportInputR28.SupportedBetween"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalSourceAt"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalSourceAt
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalSourceAt"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalWallNormalization"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalWallNormalization
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalWallNormalization"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalLongestNormalization"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalLongestNormalization
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalLongestNormalization"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclotomicVirtualTraceComparisonInputR29.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclotomicVirtualTraceComparisonInputR29.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclotomicVirtualTraceComparisonInputR29.Input"
run_cmd do
  let declaration := `Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.CarterAssociatedSourceSupportInputR28.induced
feit_assert_only_standard_axioms Feit.CarterAssociatedSourceSupportInputR28.SupportedBetween
feit_assert_only_standard_axioms Feit.CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput
feit_assert_only_standard_axioms Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalSourceAt
feit_assert_only_standard_axioms Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalWallNormalization
feit_assert_only_standard_axioms Feit.CarterCanonicalSourceNormalizationInputR28.CanonicalLongestNormalization
feit_assert_only_standard_axioms Feit.CyclotomicVirtualTraceComparisonInputR29.Input
feit_assert_module_axioms Feit.CarterAssociatedSourceSupportInputR28
feit_assert_module_axioms Feit.CarterCanonicalSourceNormalizationInputR28
feit_assert_module_axioms Feit.CyclotomicVirtualTraceComparisonInputR29
