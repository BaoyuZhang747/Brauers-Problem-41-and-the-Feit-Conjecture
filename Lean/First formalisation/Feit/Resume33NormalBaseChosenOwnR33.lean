import Feit.AxiomGate
import Feit.NormalBaseCorrespondenceFixednessR33
import Feit.NormalBaseArbitraryInducedFieldR33
import Feit.NormalBaseChosenCorrespondenceR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.NormalBaseCorrespondenceFixednessR33.mixed_iff
  unless declaration.toString == "Feit.NormalBaseCorrespondenceFixednessR33.mixed_iff" do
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
  let declaration := `Feit.NormalBaseCorrespondenceFixednessR33.galois_domain_iff
  unless declaration.toString == "Feit.NormalBaseCorrespondenceFixednessR33.galois_domain_iff" do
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
  let declaration := `Feit.NormalBaseCorrespondenceFixednessR33.normal_character_invariant
  unless declaration.toString == "Feit.NormalBaseCorrespondenceFixednessR33.normal_character_invariant" do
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
  let declaration := `Feit.NormalBaseCorrespondenceFixednessR33.mixed_forces_normal_field
  unless declaration.toString == "Feit.NormalBaseCorrespondenceFixednessR33.mixed_forces_normal_field" do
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
  let declaration := `Feit.NormalBaseArbitraryInducedFieldR33.induced_fixed_iff
  unless declaration.toString == "Feit.NormalBaseArbitraryInducedFieldR33.induced_fixed_iff" do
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
  let declaration := `Feit.NormalBaseArbitraryInducedFieldR33.field_compositum
  unless declaration.toString == "Feit.NormalBaseArbitraryInducedFieldR33.field_compositum" do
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
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.product_cover
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.product_cover" do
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
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.upperAction_product
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.upperAction_product" do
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
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.lowerAction_product
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.lowerAction_product" do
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
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.exists_induced_pair
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.exists_induced_pair" do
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
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.upperAction
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.upperAction" do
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
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.lowerAction
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.lowerAction" do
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
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.AmbientEquivariant
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.AmbientEquivariant" do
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
  for moduleName in #[`Feit.NormalBaseCorrespondenceFixednessR33, `Feit.NormalBaseArbitraryInducedFieldR33, `Feit.NormalBaseChosenCorrespondenceR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseCorrespondenceFixednessR33.mixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseCorrespondenceFixednessR33.galois_domain_iff
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseCorrespondenceFixednessR33.normal_character_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseCorrespondenceFixednessR33.mixed_forces_normal_field
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseArbitraryInducedFieldR33.induced_fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseArbitraryInducedFieldR33.field_compositum
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseChosenCorrespondenceR33.product_cover
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseChosenCorrespondenceR33.upperAction_product
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseChosenCorrespondenceR33.lowerAction_product
feit_assert_no_direct_conclusion_hypothesis Feit.NormalBaseChosenCorrespondenceR33.exists_induced_pair
run_cmd do
  let declaration := `Feit.NormalBaseChosenCorrespondenceR33.exists_induced_pair
  unless declaration.toString == "Feit.NormalBaseChosenCorrespondenceR33.exists_induced_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.NormalBaseChosenCorrespondenceR33.AmbientEquivariant"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.NormalBaseChosenCorrespondenceR33.AmbientEquivariant
run_cmd do
  logInfo "FEIT_BODY_END Feit.NormalBaseChosenCorrespondenceR33.AmbientEquivariant"
feit_assert_only_standard_axioms Feit.NormalBaseCorrespondenceFixednessR33.mixed_iff
feit_assert_only_standard_axioms Feit.NormalBaseCorrespondenceFixednessR33.galois_domain_iff
feit_assert_only_standard_axioms Feit.NormalBaseCorrespondenceFixednessR33.normal_character_invariant
feit_assert_only_standard_axioms Feit.NormalBaseCorrespondenceFixednessR33.mixed_forces_normal_field
feit_assert_only_standard_axioms Feit.NormalBaseArbitraryInducedFieldR33.induced_fixed_iff
feit_assert_only_standard_axioms Feit.NormalBaseArbitraryInducedFieldR33.field_compositum
feit_assert_only_standard_axioms Feit.NormalBaseChosenCorrespondenceR33.product_cover
feit_assert_only_standard_axioms Feit.NormalBaseChosenCorrespondenceR33.upperAction_product
feit_assert_only_standard_axioms Feit.NormalBaseChosenCorrespondenceR33.lowerAction_product
feit_assert_only_standard_axioms Feit.NormalBaseChosenCorrespondenceR33.exists_induced_pair
feit_assert_only_standard_axioms Feit.NormalBaseChosenCorrespondenceR33.upperAction
feit_assert_only_standard_axioms Feit.NormalBaseChosenCorrespondenceR33.lowerAction
feit_assert_only_standard_axioms Feit.NormalBaseChosenCorrespondenceR33.AmbientEquivariant
feit_assert_module_axioms Feit.NormalBaseCorrespondenceFixednessR33
feit_assert_module_axioms Feit.NormalBaseArbitraryInducedFieldR33
feit_assert_module_axioms Feit.NormalBaseChosenCorrespondenceR33
