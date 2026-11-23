import Feit.AxiomGate
import Feit.B3MixedOriginalLowerCentreR51
import Feit.B3MixedOriginalLowerProperR51
import Feit.B3MixedOriginalACPairingR51
import Feit.B3MixedOriginalMatchedLineR51

/-! First new-only B3 mixed lower/AC/matched cohort. Eleven serialized
values, ten limited direct controls and four complete module inventories
and axiom gates. The actual central sign, unchanged lower field, properness,
signed AC pairing and same fixed upper/lower matrix-return join are checked.
Original finite root/torus/actor and same-series GG/AC source application,
ninth HC-compatible family and full nine-character conclusion remain open.
The first geometry audit and all older artifacts are reused unchanged. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.B3MixedOriginalLowerCentreR51.original_faithful_lower,
    `Feit.B3MixedOriginalLowerCentreR51.central_trivial_line,
    `Feit.B3MixedOriginalLowerCentreR51.line_fixed_from_original_field,
    `Feit.B3MixedOriginalLowerProperR51.pair_commutative,
    `Feit.B3MixedOriginalLowerProperR51.central_enlargement_commutative,
    `Feit.B3MixedOriginalLowerProperR51.original_lower_proper,
    `Feit.B3MixedOriginalLowerProperR51.original_mixed_lower_proper,
    `Feit.B3MixedOriginalACPairingR51.original_ac_pairing,
    `Feit.B3MixedOriginalACPairingR51.original_signed_parabolic_pairing,
    `Feit.B3MixedOriginalMatchedLineR51.lowerCharacter,
    `Feit.B3MixedOriginalMatchedLineR51.original_matched_from_same_lines] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalLowerCentreR51
feit_assert_module_axioms Feit.B3MixedOriginalLowerProperR51
feit_assert_module_axioms Feit.B3MixedOriginalACPairingR51
feit_assert_module_axioms Feit.B3MixedOriginalMatchedLineR51
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerCentreR51.original_faithful_lower
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerCentreR51.central_trivial_line
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerCentreR51.line_fixed_from_original_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerProperR51.pair_commutative
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerProperR51.central_enlargement_commutative
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerProperR51.original_lower_proper
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerProperR51.original_mixed_lower_proper
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalACPairingR51.original_ac_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalACPairingR51.original_signed_parabolic_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalMatchedLineR51.original_matched_from_same_lines
feit_report_type Feit.B3MixedOriginalLowerCentreR51.original_faithful_lower
feit_report_type Feit.B3MixedOriginalLowerCentreR51.central_trivial_line
feit_report_type Feit.B3MixedOriginalLowerCentreR51.line_fixed_from_original_field
feit_report_type Feit.B3MixedOriginalLowerProperR51.pair_commutative
feit_report_type Feit.B3MixedOriginalLowerProperR51.central_enlargement_commutative
feit_report_type Feit.B3MixedOriginalLowerProperR51.original_lower_proper
feit_report_type Feit.B3MixedOriginalLowerProperR51.original_mixed_lower_proper
feit_report_type Feit.B3MixedOriginalACPairingR51.original_ac_pairing
feit_report_type Feit.B3MixedOriginalACPairingR51.original_signed_parabolic_pairing
feit_report_type Feit.B3MixedOriginalMatchedLineR51.lowerCharacter
feit_report_type Feit.B3MixedOriginalMatchedLineR51.original_matched_from_same_lines

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.B3MixedOriginalLowerCentreR51,
    `Feit.B3MixedOriginalLowerProperR51,
    `Feit.B3MixedOriginalACPairingR51,
    `Feit.B3MixedOriginalMatchedLineR51] do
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
