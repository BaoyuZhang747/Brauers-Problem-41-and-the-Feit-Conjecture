import Feit.AxiomGate
import Feit.SourceLeviSchemeFixedPointsR8
import Feit.SourceMixedGraphComparisonR36
import Feit.SelectedGraphLowerInvariantR36

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.matrixHom_injective
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.matrixHom_injective" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.matrixHom_pointEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.matrixHom_pointEquiv" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.matrixHom_inclusion
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.matrixHom_inclusion" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom_bijective
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom_bijective" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv_symm_matrix
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv_symm_matrix" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.lowerF_matrix
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.lowerF_matrix" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_matrix
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_matrix" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.lowerF_matrix
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.lowerF_matrix" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_matrix
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_matrix" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion" do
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
  let declaration := `Feit.SourceMixedGraphComparisonR36.Linear.original_cover_of_bdr_and_dl
  unless declaration.toString == "Feit.SourceMixedGraphComparisonR36.Linear.original_cover_of_bdr_and_dl" do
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
  let declaration := `Feit.SourceMixedGraphComparisonR36.Unitary.original_cover_of_bdr_and_dl
  unless declaration.toString == "Feit.SourceMixedGraphComparisonR36.Unitary.original_cover_of_bdr_and_dl" do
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
  let declaration := `Feit.SelectedGraphLowerInvariantR36.selected_lower_invariant
  unless declaration.toString == "Feit.SelectedGraphLowerInvariantR36.selected_lower_invariant" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.matrixHom
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.matrixHom" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.torusFintype
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.torusFintype" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.torusFintype" do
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
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv" do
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
  for moduleName in #[`Feit.SourceLeviSchemeFixedPointsR8, `Feit.SourceMixedGraphComparisonR36, `Feit.SelectedGraphLowerInvariantR36] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.matrixHom_injective
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.matrixHom_pointEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.matrixHom_inclusion
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv_symm_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.Linear.lowerF_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.Unitary.lowerF_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedGraphComparisonR36.Linear.original_cover_of_bdr_and_dl
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedGraphComparisonR36.Unitary.original_cover_of_bdr_and_dl
feit_assert_no_direct_conclusion_hypothesis Feit.SelectedGraphLowerInvariantR36.selected_lower_invariant
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.matrixHom
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.matrixHom" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.torusFintype
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.torusFintype" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion
  unless declaration.toString == "Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceMixedGraphComparisonR36.Linear.original_cover_of_bdr_and_dl
  unless declaration.toString == "Feit.SourceMixedGraphComparisonR36.Linear.original_cover_of_bdr_and_dl" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceMixedGraphComparisonR36.Unitary.original_cover_of_bdr_and_dl
  unless declaration.toString == "Feit.SourceMixedGraphComparisonR36.Unitary.original_cover_of_bdr_and_dl" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SelectedGraphLowerInvariantR36.selected_lower_invariant
  unless declaration.toString == "Feit.SelectedGraphLowerInvariantR36.selected_lower_invariant" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceLeviSchemeFixedPointsR8.matrixHom"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceLeviSchemeFixedPointsR8.matrixHom
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceLeviSchemeFixedPointsR8.matrixHom"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv"
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.matrixHom_injective
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.matrixHom_pointEquiv
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.matrixHom_inclusion
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom_bijective
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv_symm_matrix
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Linear.lowerF_matrix
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_matrix
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Unitary.lowerF_matrix
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_matrix
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion
feit_assert_only_standard_axioms Feit.SourceMixedGraphComparisonR36.Linear.original_cover_of_bdr_and_dl
feit_assert_only_standard_axioms Feit.SourceMixedGraphComparisonR36.Unitary.original_cover_of_bdr_and_dl
feit_assert_only_standard_axioms Feit.SelectedGraphLowerInvariantR36.selected_lower_invariant
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.matrixEquiv
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.matrixHom
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.fixedRationalHom
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.fixedRationalEquiv
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Linear.originalEquiv
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv
feit_assert_module_axioms Feit.SourceLeviSchemeFixedPointsR8
feit_assert_module_axioms Feit.SourceMixedGraphComparisonR36
feit_assert_module_axioms Feit.SelectedGraphLowerInvariantR36
