import Feit.AxiomGate
import Feit.SplitDCyclicCarrierGraphJoinR37
import Feit.SplitDOriginalRootNormR37
import Feit.SplitDSameOriginalCarrierR38
import Feit.SplitDOriginalFullInertiaR38
import Feit.SplitDSameOriginalMatchedR38
import Feit.SplitDProductExtensionsR37
import Feit.SplitDProductReturnsR37
import Feit.SplitDOriginalMatchedR38

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.SplitDCyclicCarrierGraphJoinR37.actual_carrier_product
  unless declaration.toString == "Feit.SplitDCyclicCarrierGraphJoinR37.actual_carrier_product" do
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
  let declaration := `Feit.SplitDCyclicCarrierGraphJoinR37.exists_same_line_and_return
  unless declaration.toString == "Feit.SplitDCyclicCarrierGraphJoinR37.exists_same_line_and_return" do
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
  let declaration := `Feit.SplitDOriginalRootNormR37.ordered_root_product
  unless declaration.toString == "Feit.SplitDOriginalRootNormR37.ordered_root_product" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalRootNormR37 `Feit.SplitDOriginalRootNormR37.word_power_from_norm
  unless declaration.toString == "_private.Feit.SplitDOriginalRootNormR37.0.Feit.SplitDOriginalRootNormR37.word_power_from_norm" do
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
  let declaration := `Feit.SplitDOriginalRootNormR37.exists_same_root_norm
  unless declaration.toString == "Feit.SplitDOriginalRootNormR37.exists_same_root_norm" do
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
  let declaration := `Feit.SplitDSameOriginalCarrierR38.exists_same_carrier_common_return
  unless declaration.toString == "Feit.SplitDSameOriginalCarrierR38.exists_same_carrier_common_return" do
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
  let declaration := `Feit.SplitDOriginalFullInertiaR38.same_word_full_inertia
  unless declaration.toString == "Feit.SplitDOriginalFullInertiaR38.same_word_full_inertia" do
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
  let declaration := `Feit.SplitDSameOriginalMatchedR38.exists_same_original_matched_pair
  unless declaration.toString == "Feit.SplitDSameOriginalMatchedR38.exists_same_original_matched_pair" do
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
  let declaration := `Feit.SplitDProductExtensionsR37.exists_twist_restrictions
  unless declaration.toString == "Feit.SplitDProductExtensionsR37.exists_twist_restrictions" do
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
  let declaration := `Feit.SplitDProductReturnsR37.same_extension_return
  unless declaration.toString == "Feit.SplitDProductReturnsR37.same_extension_return" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalMatchedR38 `Feit.SplitDOriginalMatchedR38.original_normal_centralizer
  unless declaration.toString == "_private.Feit.SplitDOriginalMatchedR38.0.Feit.SplitDOriginalMatchedR38.original_normal_centralizer" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalMatchedR38 `Feit.SplitDOriginalMatchedR38.original_lower_line
  unless declaration.toString == "_private.Feit.SplitDOriginalMatchedR38.0.Feit.SplitDOriginalMatchedR38.original_lower_line" do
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
  let declaration := `Feit.SplitDOriginalMatchedR38.matched_from_native_field
  unless declaration.toString == "Feit.SplitDOriginalMatchedR38.matched_from_native_field" do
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
  for moduleName in #[`Feit.SplitDCyclicCarrierGraphJoinR37, `Feit.SplitDOriginalRootNormR37, `Feit.SplitDSameOriginalCarrierR38, `Feit.SplitDOriginalFullInertiaR38, `Feit.SplitDSameOriginalMatchedR38, `Feit.SplitDProductExtensionsR37, `Feit.SplitDProductReturnsR37, `Feit.SplitDOriginalMatchedR38] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDCyclicCarrierGraphJoinR37.actual_carrier_product
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDCyclicCarrierGraphJoinR37.exists_same_line_and_return
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDOriginalRootNormR37.ordered_root_product
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalRootNormR37 `Feit.SplitDOriginalRootNormR37.word_power_from_norm
  unless declaration.toString == "_private.Feit.SplitDOriginalRootNormR37.0.Feit.SplitDOriginalRootNormR37.word_power_from_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDOriginalRootNormR37.exists_same_root_norm
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDSameOriginalCarrierR38.exists_same_carrier_common_return
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDOriginalFullInertiaR38.same_word_full_inertia
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDSameOriginalMatchedR38.exists_same_original_matched_pair
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDProductExtensionsR37.exists_twist_restrictions
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDProductReturnsR37.same_extension_return
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalMatchedR38 `Feit.SplitDOriginalMatchedR38.original_normal_centralizer
  unless declaration.toString == "_private.Feit.SplitDOriginalMatchedR38.0.Feit.SplitDOriginalMatchedR38.original_normal_centralizer" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalMatchedR38 `Feit.SplitDOriginalMatchedR38.original_lower_line
  unless declaration.toString == "_private.Feit.SplitDOriginalMatchedR38.0.Feit.SplitDOriginalMatchedR38.original_lower_line" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDOriginalMatchedR38.matched_from_native_field
run_cmd do
  let declaration := `Feit.SplitDCyclicCarrierGraphJoinR37.actual_carrier_product
  unless declaration.toString == "Feit.SplitDCyclicCarrierGraphJoinR37.actual_carrier_product" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDCyclicCarrierGraphJoinR37.exists_same_line_and_return
  unless declaration.toString == "Feit.SplitDCyclicCarrierGraphJoinR37.exists_same_line_and_return" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDOriginalRootNormR37.ordered_root_product
  unless declaration.toString == "Feit.SplitDOriginalRootNormR37.ordered_root_product" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDOriginalRootNormR37.exists_same_root_norm
  unless declaration.toString == "Feit.SplitDOriginalRootNormR37.exists_same_root_norm" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDSameOriginalCarrierR38.exists_same_carrier_common_return
  unless declaration.toString == "Feit.SplitDSameOriginalCarrierR38.exists_same_carrier_common_return" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDOriginalFullInertiaR38.same_word_full_inertia
  unless declaration.toString == "Feit.SplitDOriginalFullInertiaR38.same_word_full_inertia" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDSameOriginalMatchedR38.exists_same_original_matched_pair
  unless declaration.toString == "Feit.SplitDSameOriginalMatchedR38.exists_same_original_matched_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDProductExtensionsR37.exists_twist_restrictions
  unless declaration.toString == "Feit.SplitDProductExtensionsR37.exists_twist_restrictions" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDProductReturnsR37.same_extension_return
  unless declaration.toString == "Feit.SplitDProductReturnsR37.same_extension_return" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDOriginalMatchedR38.matched_from_native_field
  unless declaration.toString == "Feit.SplitDOriginalMatchedR38.matched_from_native_field" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
feit_assert_only_standard_axioms Feit.SplitDCyclicCarrierGraphJoinR37.actual_carrier_product
feit_assert_only_standard_axioms Feit.SplitDCyclicCarrierGraphJoinR37.exists_same_line_and_return
feit_assert_only_standard_axioms Feit.SplitDOriginalRootNormR37.ordered_root_product
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalRootNormR37 `Feit.SplitDOriginalRootNormR37.word_power_from_norm
  unless declaration.toString == "_private.Feit.SplitDOriginalRootNormR37.0.Feit.SplitDOriginalRootNormR37.word_power_from_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SplitDOriginalRootNormR37.exists_same_root_norm
feit_assert_only_standard_axioms Feit.SplitDSameOriginalCarrierR38.exists_same_carrier_common_return
feit_assert_only_standard_axioms Feit.SplitDOriginalFullInertiaR38.same_word_full_inertia
feit_assert_only_standard_axioms Feit.SplitDSameOriginalMatchedR38.exists_same_original_matched_pair
feit_assert_only_standard_axioms Feit.SplitDProductExtensionsR37.exists_twist_restrictions
feit_assert_only_standard_axioms Feit.SplitDProductReturnsR37.same_extension_return
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalMatchedR38 `Feit.SplitDOriginalMatchedR38.original_normal_centralizer
  unless declaration.toString == "_private.Feit.SplitDOriginalMatchedR38.0.Feit.SplitDOriginalMatchedR38.original_normal_centralizer" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalMatchedR38 `Feit.SplitDOriginalMatchedR38.original_lower_line
  unless declaration.toString == "_private.Feit.SplitDOriginalMatchedR38.0.Feit.SplitDOriginalMatchedR38.original_lower_line" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SplitDOriginalMatchedR38.matched_from_native_field
feit_assert_module_axioms Feit.SplitDCyclicCarrierGraphJoinR37
feit_assert_module_axioms Feit.SplitDOriginalRootNormR37
feit_assert_module_axioms Feit.SplitDSameOriginalCarrierR38
feit_assert_module_axioms Feit.SplitDOriginalFullInertiaR38
feit_assert_module_axioms Feit.SplitDSameOriginalMatchedR38
feit_assert_module_axioms Feit.SplitDProductExtensionsR37
feit_assert_module_axioms Feit.SplitDProductReturnsR37
feit_assert_module_axioms Feit.SplitDOriginalMatchedR38
