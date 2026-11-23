import Feit.AxiomGate
import Feit.ReeCubicPhaseR37
import Feit.ReeCubicGeneratorTransportR37
import Feit.ReeCuspidalOddGlobalR37

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.ReeCubicPhaseR37.compatible_six_root
  unless declaration.toString == "Feit.ReeCubicPhaseR37.compatible_six_root" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.ReeCubicPhaseR37 `Feit.ReeCubicPhaseR37.exists_index
  unless declaration.toString == "_private.Feit.ReeCubicPhaseR37.0.Feit.ReeCubicPhaseR37.exists_index" do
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
  let declaration := `Feit.ReeCubicPhaseR37.same_gamma_and_phase
  unless declaration.toString == "Feit.ReeCubicPhaseR37.same_gamma_and_phase" do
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
  let declaration := `Feit.ReeCubicPhaseR37.prescribed_three_line
  unless declaration.toString == "Feit.ReeCubicPhaseR37.prescribed_three_line" do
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
  let declaration := `Feit.ReeCubicGeneratorTransportR37.same_cyclic_subgroup
  unless declaration.toString == "Feit.ReeCubicGeneratorTransportR37.same_cyclic_subgroup" do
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
  let declaration := `Feit.ReeCubicGeneratorTransportR37.same_upper_returns
  unless declaration.toString == "Feit.ReeCubicGeneratorTransportR37.same_upper_returns" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.fieldCase
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.fieldCase" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.exists_returns
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.exists_returns" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.finiteAmbient
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.finiteAmbient" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.coefficientField
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.coefficientField" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.baseField
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.baseField" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.Places
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.Places" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.Models
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.Models" do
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
  let declaration := `Feit.ReeCuspidalOddGlobalR37.localBaseEmbedding
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.localBaseEmbedding" do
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
  for moduleName in #[`Feit.ReeCubicPhaseR37, `Feit.ReeCubicGeneratorTransportR37, `Feit.ReeCuspidalOddGlobalR37] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicPhaseR37.compatible_six_root
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ReeCubicPhaseR37 `Feit.ReeCubicPhaseR37.exists_index
  unless declaration.toString == "_private.Feit.ReeCubicPhaseR37.0.Feit.ReeCubicPhaseR37.exists_index" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicPhaseR37.same_gamma_and_phase
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicPhaseR37.prescribed_three_line
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicGeneratorTransportR37.same_cyclic_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicGeneratorTransportR37.same_upper_returns
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCuspidalOddGlobalR37.fieldCase
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCuspidalOddGlobalR37.exists_returns
run_cmd do
  let declaration := `Feit.ReeCubicPhaseR37.compatible_six_root
  unless declaration.toString == "Feit.ReeCubicPhaseR37.compatible_six_root" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ReeCubicPhaseR37.same_gamma_and_phase
  unless declaration.toString == "Feit.ReeCubicPhaseR37.same_gamma_and_phase" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ReeCubicPhaseR37.prescribed_three_line
  unless declaration.toString == "Feit.ReeCubicPhaseR37.prescribed_three_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ReeCubicGeneratorTransportR37.same_upper_returns
  unless declaration.toString == "Feit.ReeCubicGeneratorTransportR37.same_upper_returns" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ReeCuspidalOddGlobalR37.exists_returns
  unless declaration.toString == "Feit.ReeCuspidalOddGlobalR37.exists_returns" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ReeCuspidalOddGlobalR37.finiteAmbient"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ReeCuspidalOddGlobalR37.finiteAmbient
run_cmd do
  logInfo "FEIT_BODY_END Feit.ReeCuspidalOddGlobalR37.finiteAmbient"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ReeCuspidalOddGlobalR37.coefficientField"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ReeCuspidalOddGlobalR37.coefficientField
run_cmd do
  logInfo "FEIT_BODY_END Feit.ReeCuspidalOddGlobalR37.coefficientField"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ReeCuspidalOddGlobalR37.baseField"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ReeCuspidalOddGlobalR37.baseField
run_cmd do
  logInfo "FEIT_BODY_END Feit.ReeCuspidalOddGlobalR37.baseField"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ReeCuspidalOddGlobalR37.Places"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ReeCuspidalOddGlobalR37.Places
run_cmd do
  logInfo "FEIT_BODY_END Feit.ReeCuspidalOddGlobalR37.Places"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ReeCuspidalOddGlobalR37.Models"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ReeCuspidalOddGlobalR37.Models
run_cmd do
  logInfo "FEIT_BODY_END Feit.ReeCuspidalOddGlobalR37.Models"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ReeCuspidalOddGlobalR37.localBaseEmbedding"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ReeCuspidalOddGlobalR37.localBaseEmbedding
run_cmd do
  logInfo "FEIT_BODY_END Feit.ReeCuspidalOddGlobalR37.localBaseEmbedding"
feit_assert_only_standard_axioms Feit.ReeCubicPhaseR37.compatible_six_root
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ReeCubicPhaseR37 `Feit.ReeCubicPhaseR37.exists_index
  unless declaration.toString == "_private.Feit.ReeCubicPhaseR37.0.Feit.ReeCubicPhaseR37.exists_index" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.ReeCubicPhaseR37.same_gamma_and_phase
feit_assert_only_standard_axioms Feit.ReeCubicPhaseR37.prescribed_three_line
feit_assert_only_standard_axioms Feit.ReeCubicGeneratorTransportR37.same_cyclic_subgroup
feit_assert_only_standard_axioms Feit.ReeCubicGeneratorTransportR37.same_upper_returns
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.fieldCase
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.exists_returns
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.finiteAmbient
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.coefficientField
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.baseField
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.Places
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.Models
feit_assert_only_standard_axioms Feit.ReeCuspidalOddGlobalR37.localBaseEmbedding
feit_assert_module_axioms Feit.ReeCubicPhaseR37
feit_assert_module_axioms Feit.ReeCubicGeneratorTransportR37
feit_assert_module_axioms Feit.ReeCuspidalOddGlobalR37
