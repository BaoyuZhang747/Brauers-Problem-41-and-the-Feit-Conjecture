import Feit.AxiomGate
import Feit.F4MiddleLeviMatchedAssemblyR31
import Feit.CuspidalFrobeniusRootFieldR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4MiddleLeviMatchedAssemblyR31.realization_of_derived_data
  unless declaration.toString == "Feit.F4MiddleLeviMatchedAssemblyR31.realization_of_derived_data" do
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
  let declaration := `Feit.CuspidalFrobeniusRootFieldR31.frobenius_root_mem
  unless declaration.toString == "Feit.CuspidalFrobeniusRootFieldR31.frobenius_root_mem" do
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
  for moduleName in #[`Feit.F4MiddleLeviMatchedAssemblyR31, `Feit.CuspidalFrobeniusRootFieldR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviMatchedAssemblyR31.realization_of_derived_data
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalFrobeniusRootFieldR31.frobenius_root_mem
feit_assert_only_standard_axioms Feit.F4MiddleLeviMatchedAssemblyR31.realization_of_derived_data
feit_assert_only_standard_axioms Feit.CuspidalFrobeniusRootFieldR31.frobenius_root_mem
feit_assert_module_axioms Feit.F4MiddleLeviMatchedAssemblyR31
feit_assert_module_axioms Feit.CuspidalFrobeniusRootFieldR31
