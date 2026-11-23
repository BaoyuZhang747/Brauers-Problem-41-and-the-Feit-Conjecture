import Feit.AxiomGate
import Feit.HigherBSingletonFiniteSpecialTorusR54

/-! First new-only audit of the same singleton determinant-corrected SL3 torus and actual coefficient naturality.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonFiniteSpecialTorusR54.exists_finite_primal,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_injective,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_injective,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.basePair,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.primeMap,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_original,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_original,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_third,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.coefficient_frobenius] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonFiniteSpecialTorusR54
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.exists_finite_primal
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.exists_finite_primal
#print Feit.HigherBSingletonFiniteSpecialTorusR54.exists_finite_primal

feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal
#print Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal_map
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal_map
#print Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal_map

feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL
#print Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_injective
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_injective
#print Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_map
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_map
#print Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_map

feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL
#print Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_injective
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_injective
#print Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_map
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_map
#print Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_map

feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.basePair
#print Feit.HigherBSingletonFiniteSpecialTorusR54.basePair

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_map
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_map
#print Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_map

feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.primeMap
#print Feit.HigherBSingletonFiniteSpecialTorusR54.primeMap

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_original
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_original
#print Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_original

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_original
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_original
#print Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_original

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_third
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_third
#print Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_third

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonFiniteSpecialTorusR54.coefficient_frobenius
feit_report_type Feit.HigherBSingletonFiniteSpecialTorusR54.coefficient_frobenius
#print Feit.HigherBSingletonFiniteSpecialTorusR54.coefficient_frobenius

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonFiniteSpecialTorusR54.exists_finite_primal,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.finitePrimal_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_injective,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusGL_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_injective,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.torusSL_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.basePair,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_map,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.primeMap,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.basePair_original,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_original,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.commutes_third,
      `Feit.HigherBSingletonFiniteSpecialTorusR54.coefficient_frobenius] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonFiniteSpecialTorusR54] do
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

