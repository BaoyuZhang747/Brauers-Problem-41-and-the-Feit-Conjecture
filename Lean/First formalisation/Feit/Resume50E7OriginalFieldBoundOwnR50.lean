import Feit.AxiomGate
import Feit.E7MixedOriginalFieldBoundR50

/-! New-only additive original field-bound assembly audit. It preserves
SAME rho/chi/X, internally chosen d/j/b, original finite carrier and image,
and nonextension. It does not infer exact sqrt(3) equality from containment.
No exact-field proposition or prior phase/geometry audit is replayed. -/open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalFieldBoundR50.original_mixed_of_field_bound] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalFieldBoundR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFieldBoundR50.original_mixed_of_field_bound
feit_report_type Feit.E7MixedOriginalFieldBoundR50.original_mixed_of_field_bound
#print Feit.E7MixedOriginalFieldBoundR50.original_mixed_of_field_bound

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalFieldBoundR50] do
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
