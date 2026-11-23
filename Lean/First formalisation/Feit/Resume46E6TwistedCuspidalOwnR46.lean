import Feit.AxiomGate
import Feit.E6TwistedTwoHeckeDegreesR46
import Feit.E6TwistedTwoRankOneMatchedR46
import Feit.E6TwistedCuspidalLambdaR46
import Feit.E6TwistedTwoCuspidalMatchedR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! New R46 E6 rank-one/cuspidal applications only. Serialized type/value,
module axiom inventories and limited direct-premise checks do not certify
original source applicability; the separately pinned GM page records do.
No earlier mathematical module is recompiled by this audit. -/

run_cmd do
  for declaration in #[`Feit.E6TwistedTwoHeckeDegreesR46.degree_ne, `Feit.E6TwistedTwoHeckeDegreesR46.original_induced_rational, `Feit.E6TwistedTwoRankOneMatchedR46.original_two_matched_from_rank_one, `Feit.E6TwistedCuspidalLambdaR46.rationalLine, `Feit.E6TwistedCuspidalLambdaR46.rationalLine_apply, `Feit.E6TwistedCuspidalLambdaR46.lambda, `Feit.E6TwistedCuspidalLambdaR46.lambda_apply, `Feit.E6TwistedCuspidalLambdaR46.lambda_closureValue, `Feit.E6TwistedCuspidalLambdaR46.coefficient_fixed, `Feit.E6TwistedCuspidalLambdaR46.domain_fixed, `Feit.E6TwistedCuspidalLambdaR46.original_induced_two_rational, `Feit.E6TwistedTwoCuspidalMatchedR46.original_two_matched_from_cuspidal] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedTwoHeckeDegreesR46
feit_assert_module_axioms Feit.E6TwistedTwoRankOneMatchedR46
feit_assert_module_axioms Feit.E6TwistedCuspidalLambdaR46
feit_assert_module_axioms Feit.E6TwistedTwoCuspidalMatchedR46

feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoHeckeDegreesR46.degree_ne
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoHeckeDegreesR46.original_induced_rational
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoRankOneMatchedR46.original_two_matched_from_rank_one
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLambdaR46.rationalLine_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLambdaR46.lambda_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLambdaR46.lambda_closureValue
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLambdaR46.coefficient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLambdaR46.domain_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLambdaR46.original_induced_two_rational
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedTwoCuspidalMatchedR46.original_two_matched_from_cuspidal

feit_report_type Feit.E6TwistedTwoHeckeDegreesR46.degree_ne
feit_report_type Feit.E6TwistedCuspidalLambdaR46.original_induced_two_rational
feit_report_type Feit.E6TwistedTwoCuspidalMatchedR46.original_two_matched_from_cuspidal

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedTwoHeckeDegreesR46, `Feit.E6TwistedTwoRankOneMatchedR46, `Feit.E6TwistedCuspidalLambdaR46, `Feit.E6TwistedTwoCuspidalMatchedR46] do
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
