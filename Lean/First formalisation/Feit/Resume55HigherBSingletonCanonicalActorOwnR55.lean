import Feit.AxiomGate
import Feit.HigherBSingletonCanonicalActorR55

/-! First new-only audit of the actual Omega canonical action comparison.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.HigherBSingletonCanonicalActorR55.omegaEquiv,
      `Feit.HigherBSingletonCanonicalActorR55.canonicalEquiv,
      `Feit.HigherBSingletonCanonicalActorR55.conjugation_eq_canonical,
      `Feit.HigherBSingletonCanonicalActorR55.conjugation_injective,
      `Feit.HigherBSingletonCanonicalActorR55.conjugation_surjective,
      `Feit.HigherBSingletonCanonicalActorR55.centralizer_eq_bot] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonCanonicalActorR55
feit_report_type Feit.HigherBSingletonCanonicalActorR55.omegaEquiv
#print Feit.HigherBSingletonCanonicalActorR55.omegaEquiv

feit_report_type Feit.HigherBSingletonCanonicalActorR55.canonicalEquiv
#print Feit.HigherBSingletonCanonicalActorR55.canonicalEquiv

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonCanonicalActorR55.conjugation_eq_canonical
feit_report_type Feit.HigherBSingletonCanonicalActorR55.conjugation_eq_canonical
#print Feit.HigherBSingletonCanonicalActorR55.conjugation_eq_canonical

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonCanonicalActorR55.conjugation_injective
feit_report_type Feit.HigherBSingletonCanonicalActorR55.conjugation_injective
#print Feit.HigherBSingletonCanonicalActorR55.conjugation_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonCanonicalActorR55.conjugation_surjective
feit_report_type Feit.HigherBSingletonCanonicalActorR55.conjugation_surjective
#print Feit.HigherBSingletonCanonicalActorR55.conjugation_surjective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonCanonicalActorR55.centralizer_eq_bot
feit_report_type Feit.HigherBSingletonCanonicalActorR55.centralizer_eq_bot
#print Feit.HigherBSingletonCanonicalActorR55.centralizer_eq_bot

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.HigherBSingletonCanonicalActorR55.omegaEquiv,
      `Feit.HigherBSingletonCanonicalActorR55.canonicalEquiv,
      `Feit.HigherBSingletonCanonicalActorR55.conjugation_eq_canonical,
      `Feit.HigherBSingletonCanonicalActorR55.conjugation_injective,
      `Feit.HigherBSingletonCanonicalActorR55.conjugation_surjective,
      `Feit.HigherBSingletonCanonicalActorR55.centralizer_eq_bot] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonCanonicalActorR55] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

