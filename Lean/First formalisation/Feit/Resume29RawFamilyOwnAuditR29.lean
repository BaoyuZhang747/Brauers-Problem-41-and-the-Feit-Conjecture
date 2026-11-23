import Feit.AxiomGate
import Feit.CuspidalSignedFrobeniusFamilyR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CuspidalSignedFrobeniusFamilyR29.Data
  unless declaration.toString == "Feit.CuspidalSignedFrobeniusFamilyR29.Data" do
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
  let declaration := `Feit.CuspidalSignedFrobeniusFamilyR29.Input
  unless declaration.toString == "Feit.CuspidalSignedFrobeniusFamilyR29.Input" do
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
  for moduleName in #[`Feit.CuspidalSignedFrobeniusFamilyR29] do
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
feit_report_type Feit.CuspidalSignedFrobeniusFamilyR29.Data
feit_report_type Feit.CuspidalSignedFrobeniusFamilyR29.Input
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CuspidalSignedFrobeniusFamilyR29.Data"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CuspidalSignedFrobeniusFamilyR29.Data
run_cmd do
  logInfo "FEIT_BODY_END Feit.CuspidalSignedFrobeniusFamilyR29.Data"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CuspidalSignedFrobeniusFamilyR29.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CuspidalSignedFrobeniusFamilyR29.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.CuspidalSignedFrobeniusFamilyR29.Input"
run_cmd do
  let declaration := `Feit.CuspidalSignedFrobeniusFamilyR29.Data.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.CuspidalSignedFrobeniusFamilyR29.Data
feit_assert_only_standard_axioms Feit.CuspidalSignedFrobeniusFamilyR29.Input
feit_assert_module_axioms Feit.CuspidalSignedFrobeniusFamilyR29
