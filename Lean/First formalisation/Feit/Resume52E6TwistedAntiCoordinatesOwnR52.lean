import Feit.AxiomGate
import Feit.E6TwistedAntiOriginalCoordinatesR52

/-! First new-only exact stored-declaration audit. Parent math must pass
before this audit is admitted. No ancestor is re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiOriginalCoordinatesR52.Vec,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.Mat,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.cartan,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.simple,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.gamma,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.reflection,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.word,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.v2,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.v4,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.mu,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.r,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.gammaR,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.b1,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.b2,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.y,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.roots,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.pairing,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_parameter_pairings,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_parameters,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.residue2,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.residue4,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue2_order,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue4_order,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_mu_gamma,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_fifteen_reflections,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_root_words,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_five_root_gram,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_roots,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_central_line,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.a,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_mu,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_roots,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.parameterCharacter,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_integrality,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_pairings,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_square_pairing,
      `Feit.E6TwistedAntiOriginalCoordinatesR52.original_nontrivial_two_torsion_pairing] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiOriginalCoordinatesR52
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.Vec
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.Mat
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.cartan
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.simple
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.gamma
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.reflection
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.word
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.v2
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.v4
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.mu
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.r
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.gammaR
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.b1
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.b2
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.y
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.roots
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.pairing
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_parameter_pairings
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_parameter_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_parameters
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_parameters
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.residue2
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.residue4
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue2_order
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue2_order
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue4_order
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue4_order
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_mu_gamma
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_mu_gamma
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_fifteen_reflections
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_fifteen_reflections
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_root_words
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_root_words
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_five_root_gram
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_five_root_gram
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_roots
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_roots
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_central_line
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_central_line
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.a
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_mu
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_mu
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_roots
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_roots
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.parameterCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_integrality
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_integrality
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_pairings
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_square_pairing
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_square_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalCoordinatesR52.original_nontrivial_two_torsion_pairing
feit_report_type Feit.E6TwistedAntiOriginalCoordinatesR52.original_nontrivial_two_torsion_pairing

#print Feit.E6TwistedAntiOriginalCoordinatesR52.Vec
#print Feit.E6TwistedAntiOriginalCoordinatesR52.Mat
#print Feit.E6TwistedAntiOriginalCoordinatesR52.cartan
#print Feit.E6TwistedAntiOriginalCoordinatesR52.simple
#print Feit.E6TwistedAntiOriginalCoordinatesR52.gamma
#print Feit.E6TwistedAntiOriginalCoordinatesR52.reflection
#print Feit.E6TwistedAntiOriginalCoordinatesR52.word
#print Feit.E6TwistedAntiOriginalCoordinatesR52.v2
#print Feit.E6TwistedAntiOriginalCoordinatesR52.v4
#print Feit.E6TwistedAntiOriginalCoordinatesR52.mu
#print Feit.E6TwistedAntiOriginalCoordinatesR52.r
#print Feit.E6TwistedAntiOriginalCoordinatesR52.gammaR
#print Feit.E6TwistedAntiOriginalCoordinatesR52.b1
#print Feit.E6TwistedAntiOriginalCoordinatesR52.b2
#print Feit.E6TwistedAntiOriginalCoordinatesR52.y
#print Feit.E6TwistedAntiOriginalCoordinatesR52.roots
#print Feit.E6TwistedAntiOriginalCoordinatesR52.pairing
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_parameter_pairings
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_parameters
#print Feit.E6TwistedAntiOriginalCoordinatesR52.residue2
#print Feit.E6TwistedAntiOriginalCoordinatesR52.residue4
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue2_order
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_residue4_order
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_mu_gamma
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_fifteen_reflections
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_root_words
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_five_root_gram
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_gamma_roots
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_central_line
#print Feit.E6TwistedAntiOriginalCoordinatesR52.a
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_mu
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_a_roots
#print Feit.E6TwistedAntiOriginalCoordinatesR52.parameterCharacter
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_integrality
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_character_pairings
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_square_pairing
#print Feit.E6TwistedAntiOriginalCoordinatesR52.original_nontrivial_two_torsion_pairing

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E6TwistedAntiOriginalCoordinatesR52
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
