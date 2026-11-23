import Feit.AxiomGate
import Feit.TitsCyclicOutsideLinesR37
import Feit.TitsLocalTwoCoreR37
import Feit.TitsLocalQuotientLineR37
import Feit.TitsFixedLocalOriginalR37
import Feit.TitsMovedCentreOneR37
import Feit.TitsMovedTableFieldsR37
import Feit.TitsFixedCyclicOriginalR37
import Feit.TitsAutomorphismGeometryR37
import Feit.TitsOriginalActionRealizationR37

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsCyclicOutsideLinesR37 `Feit.TitsCyclicOutsideLinesR37.bot_valueField
  unless declaration.toString == "_private.Feit.TitsCyclicOutsideLinesR37.0.Feit.TitsCyclicOutsideLinesR37.bot_valueField" do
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
  let declaration := `Feit.TitsCyclicOutsideLinesR37.exists_line_on_actual_outsider
  unless declaration.toString == "Feit.TitsCyclicOutsideLinesR37.exists_line_on_actual_outsider" do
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
  let declaration := `Feit.TitsLocalTwoCoreR37.faithful_five_semidirect_two_core
  unless declaration.toString == "Feit.TitsLocalTwoCoreR37.faithful_five_semidirect_two_core" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TitsLocalTwoCoreR37 `Feit.TitsLocalTwoCoreR37.supplement_of_two_core_gap
  unless declaration.toString == "_private.Feit.TitsLocalTwoCoreR37.0.Feit.TitsLocalTwoCoreR37.supplement_of_two_core_gap" do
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
  let declaration := `Feit.TitsLocalTwoCoreR37.actual_local_quotient_surjective
  unless declaration.toString == "Feit.TitsLocalTwoCoreR37.actual_local_quotient_surjective" do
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
  let declaration := `Feit.TitsLocalQuotientLineR37.exists_same_quotient_line
  unless declaration.toString == "Feit.TitsLocalQuotientLineR37.exists_same_quotient_line" do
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
  let declaration := `Feit.TitsFixedLocalOriginalR37.exists_same_local_pair
  unless declaration.toString == "Feit.TitsFixedLocalOriginalR37.exists_same_local_pair" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TitsFixedLocalOriginalR37 `Feit.TitsFixedLocalOriginalR37.involution_centralizer_geometry
  unless declaration.toString == "_private.Feit.TitsFixedLocalOriginalR37.0.Feit.TitsFixedLocalOriginalR37.involution_centralizer_geometry" do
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
  let declaration := `Feit.TitsMovedCentreOneR37.exists_same_moved_realization
  unless declaration.toString == "Feit.TitsMovedCentreOneR37.exists_same_moved_realization" do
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
  let declaration := `Feit.TitsMovedTableFieldsR37.exists_from_five_literal_fields
  unless declaration.toString == "Feit.TitsMovedTableFieldsR37.exists_from_five_literal_fields" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TitsFixedCyclicOriginalR37 `Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value
  unless declaration.toString == "_private.Feit.TitsFixedCyclicOriginalR37.0.Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value" do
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
  let declaration := `Feit.TitsFixedCyclicOriginalR37.exists_from_rational_or_cubic_table_field
  unless declaration.toString == "Feit.TitsFixedCyclicOriginalR37.exists_from_rational_or_cubic_table_field" do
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
  let declaration := `Feit.TitsAutomorphismGeometryR37.center_and_inner_centralizer
  unless declaration.toString == "Feit.TitsAutomorphismGeometryR37.center_and_inner_centralizer" do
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
  let declaration := `Feit.TitsAutomorphismGeometryR37.index_two_full_stabilizer
  unless declaration.toString == "Feit.TitsAutomorphismGeometryR37.index_two_full_stabilizer" do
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
  let declaration := `Feit.TitsOriginalActionRealizationR37.exists_same_original_realization
  unless declaration.toString == "Feit.TitsOriginalActionRealizationR37.exists_same_original_realization" do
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
  for moduleName in #[`Feit.TitsCyclicOutsideLinesR37, `Feit.TitsLocalTwoCoreR37, `Feit.TitsLocalQuotientLineR37, `Feit.TitsFixedLocalOriginalR37, `Feit.TitsMovedCentreOneR37, `Feit.TitsMovedTableFieldsR37, `Feit.TitsFixedCyclicOriginalR37, `Feit.TitsAutomorphismGeometryR37, `Feit.TitsOriginalActionRealizationR37] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TitsCyclicOutsideLinesR37 `Feit.TitsCyclicOutsideLinesR37.bot_valueField
  unless declaration.toString == "_private.Feit.TitsCyclicOutsideLinesR37.0.Feit.TitsCyclicOutsideLinesR37.bot_valueField" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TitsCyclicOutsideLinesR37.exists_line_on_actual_outsider
feit_assert_no_direct_conclusion_hypothesis Feit.TitsLocalTwoCoreR37.faithful_five_semidirect_two_core
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsLocalTwoCoreR37 `Feit.TitsLocalTwoCoreR37.supplement_of_two_core_gap
  unless declaration.toString == "_private.Feit.TitsLocalTwoCoreR37.0.Feit.TitsLocalTwoCoreR37.supplement_of_two_core_gap" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TitsLocalTwoCoreR37.actual_local_quotient_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.TitsLocalQuotientLineR37.exists_same_quotient_line
feit_assert_no_direct_conclusion_hypothesis Feit.TitsFixedLocalOriginalR37.exists_same_local_pair
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsFixedLocalOriginalR37 `Feit.TitsFixedLocalOriginalR37.involution_centralizer_geometry
  unless declaration.toString == "_private.Feit.TitsFixedLocalOriginalR37.0.Feit.TitsFixedLocalOriginalR37.involution_centralizer_geometry" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TitsMovedCentreOneR37.exists_same_moved_realization
feit_assert_no_direct_conclusion_hypothesis Feit.TitsMovedTableFieldsR37.exists_from_five_literal_fields
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsFixedCyclicOriginalR37 `Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value
  unless declaration.toString == "_private.Feit.TitsFixedCyclicOriginalR37.0.Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TitsFixedCyclicOriginalR37.exists_from_rational_or_cubic_table_field
feit_assert_no_direct_conclusion_hypothesis Feit.TitsAutomorphismGeometryR37.center_and_inner_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.TitsAutomorphismGeometryR37.index_two_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalActionRealizationR37.exists_same_original_realization
run_cmd do
  let declaration := `Feit.TitsCyclicOutsideLinesR37.exists_line_on_actual_outsider
  unless declaration.toString == "Feit.TitsCyclicOutsideLinesR37.exists_line_on_actual_outsider" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsLocalTwoCoreR37.faithful_five_semidirect_two_core
  unless declaration.toString == "Feit.TitsLocalTwoCoreR37.faithful_five_semidirect_two_core" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsLocalTwoCoreR37.actual_local_quotient_surjective
  unless declaration.toString == "Feit.TitsLocalTwoCoreR37.actual_local_quotient_surjective" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsLocalQuotientLineR37.exists_same_quotient_line
  unless declaration.toString == "Feit.TitsLocalQuotientLineR37.exists_same_quotient_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsFixedLocalOriginalR37.exists_same_local_pair
  unless declaration.toString == "Feit.TitsFixedLocalOriginalR37.exists_same_local_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsMovedCentreOneR37.exists_same_moved_realization
  unless declaration.toString == "Feit.TitsMovedCentreOneR37.exists_same_moved_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsMovedTableFieldsR37.exists_from_five_literal_fields
  unless declaration.toString == "Feit.TitsMovedTableFieldsR37.exists_from_five_literal_fields" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsFixedCyclicOriginalR37.exists_from_rational_or_cubic_table_field
  unless declaration.toString == "Feit.TitsFixedCyclicOriginalR37.exists_from_rational_or_cubic_table_field" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsAutomorphismGeometryR37.center_and_inner_centralizer
  unless declaration.toString == "Feit.TitsAutomorphismGeometryR37.center_and_inner_centralizer" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsAutomorphismGeometryR37.index_two_full_stabilizer
  unless declaration.toString == "Feit.TitsAutomorphismGeometryR37.index_two_full_stabilizer" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.TitsOriginalActionRealizationR37.exists_same_original_realization
  unless declaration.toString == "Feit.TitsOriginalActionRealizationR37.exists_same_original_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsFixedCyclicOriginalR37 `Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value
  unless declaration.toString == "_private.Feit.TitsFixedCyclicOriginalR37.0.Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsCyclicOutsideLinesR37 `Feit.TitsCyclicOutsideLinesR37.bot_valueField
  unless declaration.toString == "_private.Feit.TitsCyclicOutsideLinesR37.0.Feit.TitsCyclicOutsideLinesR37.bot_valueField" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TitsCyclicOutsideLinesR37.exists_line_on_actual_outsider
feit_assert_only_standard_axioms Feit.TitsLocalTwoCoreR37.faithful_five_semidirect_two_core
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsLocalTwoCoreR37 `Feit.TitsLocalTwoCoreR37.supplement_of_two_core_gap
  unless declaration.toString == "_private.Feit.TitsLocalTwoCoreR37.0.Feit.TitsLocalTwoCoreR37.supplement_of_two_core_gap" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TitsLocalTwoCoreR37.actual_local_quotient_surjective
feit_assert_only_standard_axioms Feit.TitsLocalQuotientLineR37.exists_same_quotient_line
feit_assert_only_standard_axioms Feit.TitsFixedLocalOriginalR37.exists_same_local_pair
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsFixedLocalOriginalR37 `Feit.TitsFixedLocalOriginalR37.involution_centralizer_geometry
  unless declaration.toString == "_private.Feit.TitsFixedLocalOriginalR37.0.Feit.TitsFixedLocalOriginalR37.involution_centralizer_geometry" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TitsMovedCentreOneR37.exists_same_moved_realization
feit_assert_only_standard_axioms Feit.TitsMovedTableFieldsR37.exists_from_five_literal_fields
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TitsFixedCyclicOriginalR37 `Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value
  unless declaration.toString == "_private.Feit.TitsFixedCyclicOriginalR37.0.Feit.TitsFixedCyclicOriginalR37.exists_from_odd_value" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TitsFixedCyclicOriginalR37.exists_from_rational_or_cubic_table_field
feit_assert_only_standard_axioms Feit.TitsAutomorphismGeometryR37.center_and_inner_centralizer
feit_assert_only_standard_axioms Feit.TitsAutomorphismGeometryR37.index_two_full_stabilizer
feit_assert_only_standard_axioms Feit.TitsOriginalActionRealizationR37.exists_same_original_realization
feit_assert_module_axioms Feit.TitsCyclicOutsideLinesR37
feit_assert_module_axioms Feit.TitsLocalTwoCoreR37
feit_assert_module_axioms Feit.TitsLocalQuotientLineR37
feit_assert_module_axioms Feit.TitsFixedLocalOriginalR37
feit_assert_module_axioms Feit.TitsMovedCentreOneR37
feit_assert_module_axioms Feit.TitsMovedTableFieldsR37
feit_assert_module_axioms Feit.TitsFixedCyclicOriginalR37
feit_assert_module_axioms Feit.TitsAutomorphismGeometryR37
feit_assert_module_axioms Feit.TitsOriginalActionRealizationR37
