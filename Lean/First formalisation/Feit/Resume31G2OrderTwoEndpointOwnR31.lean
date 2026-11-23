import Feit.AxiomGate
import Feit.G2OrderTwoOriginalCallerR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.exists_stable_borel
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.exists_stable_borel" do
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
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.realization
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.realization" do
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
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.original_realization
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.original_realization" do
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
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.QuadraticBorelData
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.QuadraticBorelData" do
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
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.borelCharacter
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.borelCharacter" do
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
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.precomposition
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.precomposition" do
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
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.FullHeckeModel
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.FullHeckeModel" do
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
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.HeckeSource
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.HeckeSource" do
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
  for moduleName in #[`Feit.G2OrderTwoOriginalCallerR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.G2OrderTwoOriginalCallerR31.exists_stable_borel
feit_assert_no_direct_conclusion_hypothesis Feit.G2OrderTwoOriginalCallerR31.realization
feit_assert_no_direct_conclusion_hypothesis Feit.G2OrderTwoOriginalCallerR31.original_realization
run_cmd do
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.original_realization
  unless declaration.toString == "Feit.G2OrderTwoOriginalCallerR31.original_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.original_realization
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Nonempty 1 do
        throwError "Expected exact Nonempty conclusion on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      unless domain.isAppOf ``Feit.CyclotomicMatchedPairRealization do
        throwError "Expected actual matched-realization domain on {declaration}"
      withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames true).setBool `pp.notation true)) do
        logInfo m!"FEIT_NONEMPTY_DOMAIN {declaration}: {domain}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OrderTwoOriginalCallerR31.QuadraticBorelData"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OrderTwoOriginalCallerR31.QuadraticBorelData
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OrderTwoOriginalCallerR31.QuadraticBorelData"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OrderTwoOriginalCallerR31.FullHeckeModel"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OrderTwoOriginalCallerR31.FullHeckeModel
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OrderTwoOriginalCallerR31.FullHeckeModel"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2OrderTwoOriginalCallerR31.HeckeSource"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2OrderTwoOriginalCallerR31.HeckeSource
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2OrderTwoOriginalCallerR31.HeckeSource"
run_cmd do
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.QuadraticBorelData.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.FullHeckeModel.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2OrderTwoOriginalCallerR31.HeckeSource.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => (((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.exists_stable_borel
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.realization
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.original_realization
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.QuadraticBorelData
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.borelCharacter
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.precomposition
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.FullHeckeModel
feit_assert_only_standard_axioms Feit.G2OrderTwoOriginalCallerR31.HeckeSource
feit_assert_module_axioms Feit.G2OrderTwoOriginalCallerR31
