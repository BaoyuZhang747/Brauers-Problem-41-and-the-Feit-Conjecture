import Feit.AxiomGate
import Feit.E8OriginalIrreducibleInductionR48
import Feit.E8OriginalIrreducibleFullActorR48

/-! Focused new-only serialized expression checks for the original E8 irreducible-HC branch
and original full actor/parabolic connection. Only these two new
modules are checked. No old audit replay. This does not establish inhabitation
of the cited original-object dictionary or the entire split-prime proposition.
Printed pretty-printer elisions are not expression placeholders. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8OriginalIrreducibleInductionR48.original_induced_matched, `Feit.E8OriginalIrreducibleFullActorR48.original_irreducible_full_actor] do
    let info ← getConstInfo declaration
    let some value ← pure (info.value? (allowOpaque := true))
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8OriginalIrreducibleInductionR48
feit_assert_module_axioms Feit.E8OriginalIrreducibleFullActorR48

feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalIrreducibleInductionR48.original_induced_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalIrreducibleFullActorR48.original_irreducible_full_actor

feit_report_type Feit.E8OriginalIrreducibleInductionR48.original_induced_matched
feit_report_type Feit.E8OriginalIrreducibleFullActorR48.original_irreducible_full_actor

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8OriginalIrreducibleInductionR48, `Feit.E8OriginalIrreducibleFullActorR48] do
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
