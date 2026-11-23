import Feit.AxiomGate
import Feit.E6TwistedAntiUnequalActorR54

/-! First new-only unequal ANTI actual square actor audit. Actual parent pass is required. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiUnequalActorR54.character_transport,
      `Feit.E6TwistedAntiUnequalActorR54.character_fixed_iff_square,
      `Feit.E6TwistedAntiUnequalActorR54.squareActor,
      `Feit.E6TwistedAntiUnequalActorR54.squareActor_injective,
      `Feit.E6TwistedAntiUnequalActorR54.squareActor_range,
      `Feit.E6TwistedAntiUnequalActorR54.squareActor_conjugation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiUnequalActorR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiUnequalActorR54.character_transport
feit_report_type Feit.E6TwistedAntiUnequalActorR54.character_transport
#print Feit.E6TwistedAntiUnequalActorR54.character_transport
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiUnequalActorR54.character_fixed_iff_square
feit_report_type Feit.E6TwistedAntiUnequalActorR54.character_fixed_iff_square
#print Feit.E6TwistedAntiUnequalActorR54.character_fixed_iff_square
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiUnequalActorR54.squareActor
feit_report_type Feit.E6TwistedAntiUnequalActorR54.squareActor
#print Feit.E6TwistedAntiUnequalActorR54.squareActor
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiUnequalActorR54.squareActor_injective
feit_report_type Feit.E6TwistedAntiUnequalActorR54.squareActor_injective
#print Feit.E6TwistedAntiUnequalActorR54.squareActor_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiUnequalActorR54.squareActor_range
feit_report_type Feit.E6TwistedAntiUnequalActorR54.squareActor_range
#print Feit.E6TwistedAntiUnequalActorR54.squareActor_range
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiUnequalActorR54.squareActor_conjugation
feit_report_type Feit.E6TwistedAntiUnequalActorR54.squareActor_conjugation
#print Feit.E6TwistedAntiUnequalActorR54.squareActor_conjugation

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E6TwistedAntiUnequalActorR54
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
