import Feit.AxiomGate
import Feit.E7DiagonalNormalizedCarrierLineR38
import Feit.E7DiagonalCarrierReturnsR38
import Feit.E7DiagonalProductLineR38
import Feit.E7DiagonalUpperExponentR38

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.E7DiagonalNormalizedCarrierLineR38.exists_line
  unless declaration.toString == "Feit.E7DiagonalNormalizedCarrierLineR38.exists_line" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7DiagonalCarrierReturnsR38 `Feit.E7DiagonalCarrierReturnsR38.carrier_le_map_subgroup
  unless declaration.toString == "_private.Feit.E7DiagonalCarrierReturnsR38.0.Feit.E7DiagonalCarrierReturnsR38.carrier_le_map_subgroup" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7DiagonalCarrierReturnsR38 `Feit.E7DiagonalCarrierReturnsR38.carrier_hom_ext
  unless declaration.toString == "_private.Feit.E7DiagonalCarrierReturnsR38.0.Feit.E7DiagonalCarrierReturnsR38.carrier_hom_ext" do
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
  let declaration := `Feit.E7DiagonalCarrierReturnsR38.coefficient_return
  unless declaration.toString == "Feit.E7DiagonalCarrierReturnsR38.coefficient_return" do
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
  let declaration := `Feit.E7DiagonalCarrierReturnsR38.range_le
  unless declaration.toString == "Feit.E7DiagonalCarrierReturnsR38.range_le" do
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
  let declaration := `Feit.E7DiagonalProductLineR38.exists_line
  unless declaration.toString == "Feit.E7DiagonalProductLineR38.exists_line" do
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
  let declaration := `Feit.E7DiagonalUpperExponentR38.exists_same_upper_exponent
  unless declaration.toString == "Feit.E7DiagonalUpperExponentR38.exists_same_upper_exponent" do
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
  for moduleName in #[`Feit.E7DiagonalNormalizedCarrierLineR38, `Feit.E7DiagonalCarrierReturnsR38, `Feit.E7DiagonalProductLineR38, `Feit.E7DiagonalUpperExponentR38] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.E7DiagonalNormalizedCarrierLineR38.exists_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7DiagonalCarrierReturnsR38 `Feit.E7DiagonalCarrierReturnsR38.carrier_le_map_subgroup
  unless declaration.toString == "_private.Feit.E7DiagonalCarrierReturnsR38.0.Feit.E7DiagonalCarrierReturnsR38.carrier_le_map_subgroup" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7DiagonalCarrierReturnsR38 `Feit.E7DiagonalCarrierReturnsR38.carrier_hom_ext
  unless declaration.toString == "_private.Feit.E7DiagonalCarrierReturnsR38.0.Feit.E7DiagonalCarrierReturnsR38.carrier_hom_ext" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7DiagonalCarrierReturnsR38.coefficient_return
feit_assert_no_direct_conclusion_hypothesis Feit.E7DiagonalCarrierReturnsR38.range_le
feit_assert_no_direct_conclusion_hypothesis Feit.E7DiagonalProductLineR38.exists_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7DiagonalUpperExponentR38.exists_same_upper_exponent
run_cmd do
  let declaration := `Feit.E7DiagonalNormalizedCarrierLineR38.exists_line
  unless declaration.toString == "Feit.E7DiagonalNormalizedCarrierLineR38.exists_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7DiagonalCarrierReturnsR38.coefficient_return
  unless declaration.toString == "Feit.E7DiagonalCarrierReturnsR38.coefficient_return" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7DiagonalCarrierReturnsR38.range_le
  unless declaration.toString == "Feit.E7DiagonalCarrierReturnsR38.range_le" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7DiagonalProductLineR38.exists_line
  unless declaration.toString == "Feit.E7DiagonalProductLineR38.exists_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7DiagonalUpperExponentR38.exists_same_upper_exponent
  unless declaration.toString == "Feit.E7DiagonalUpperExponentR38.exists_same_upper_exponent" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
feit_assert_only_standard_axioms Feit.E7DiagonalNormalizedCarrierLineR38.exists_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7DiagonalCarrierReturnsR38 `Feit.E7DiagonalCarrierReturnsR38.carrier_le_map_subgroup
  unless declaration.toString == "_private.Feit.E7DiagonalCarrierReturnsR38.0.Feit.E7DiagonalCarrierReturnsR38.carrier_le_map_subgroup" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7DiagonalCarrierReturnsR38 `Feit.E7DiagonalCarrierReturnsR38.carrier_hom_ext
  unless declaration.toString == "_private.Feit.E7DiagonalCarrierReturnsR38.0.Feit.E7DiagonalCarrierReturnsR38.carrier_hom_ext" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7DiagonalCarrierReturnsR38.coefficient_return
feit_assert_only_standard_axioms Feit.E7DiagonalCarrierReturnsR38.range_le
feit_assert_only_standard_axioms Feit.E7DiagonalProductLineR38.exists_line
feit_assert_only_standard_axioms Feit.E7DiagonalUpperExponentR38.exists_same_upper_exponent
feit_assert_module_axioms Feit.E7DiagonalNormalizedCarrierLineR38
feit_assert_module_axioms Feit.E7DiagonalCarrierReturnsR38
feit_assert_module_axioms Feit.E7DiagonalProductLineR38
feit_assert_module_axioms Feit.E7DiagonalUpperExponentR38
