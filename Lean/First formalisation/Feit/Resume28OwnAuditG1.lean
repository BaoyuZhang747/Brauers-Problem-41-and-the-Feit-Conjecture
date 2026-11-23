import Feit.AxiomGate
import Feit.G2PrincipalMultiplicityGroupActionR27
import Feit.CarterGammaDoubledExponentR28
import Feit.HeckeSameLabelSpecializationInputR28

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section

run_cmd do
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.normal_generator_commutation_to_hecke
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.normal_generator_commutation_to_hecke" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction_value
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction_value" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner_value
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner_value" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation_apply
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation_apply" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.multiplicity_invariant
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.multiplicity_invariant" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.same_actingUnit
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.same_actingUnit" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.actingUnit_normal_commutes
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.actingUnit_normal_commutes" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.same_corrected
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.same_corrected" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.corrected_normal_covariance
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.corrected_normal_covariance" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityCorrection_covariance
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityCorrection_covariance" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.doubled_class_weight
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.doubled_class_weight" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.class_weight_involution
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.class_weight_involution" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.scalar_double
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.scalar_double" do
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
  let declaration := `Feit.CarterGammaDoubledExponentR28.exists_doubled_exponent
  unless declaration.toString == "Feit.CarterGammaDoubledExponentR28.exists_doubled_exponent" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation" do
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
  let declaration := `Feit.G2PrincipalMultiplicityGroupActionR27.heckeLiftUnit
  unless declaration.toString == "Feit.G2PrincipalMultiplicityGroupActionR27.heckeLiftUnit" do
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
  let declaration := `Feit.HeckeSameLabelSpecializationInputR28.PolynomialFamily
  unless declaration.toString == "Feit.HeckeSameLabelSpecializationInputR28.PolynomialFamily" do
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
  let declaration := `Feit.HeckeSameLabelSpecializationInputR28.GenericFamily
  unless declaration.toString == "Feit.HeckeSameLabelSpecializationInputR28.GenericFamily" do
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
  let declaration := `Feit.HeckeSameLabelSpecializationInputR28.PositiveFamily
  unless declaration.toString == "Feit.HeckeSameLabelSpecializationInputR28.PositiveFamily" do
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
  let declaration := `Feit.HeckeSameLabelSpecializationInputR28.SourceScope
  unless declaration.toString == "Feit.HeckeSameLabelSpecializationInputR28.SourceScope" do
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
  let declaration := `Feit.HeckeSameLabelSpecializationInputR28.IntegralModelCompatible
  unless declaration.toString == "Feit.HeckeSameLabelSpecializationInputR28.IntegralModelCompatible" do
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
  let declaration := `Feit.HeckeSameLabelSpecializationInputR28.AtOneLabelInput
  unless declaration.toString == "Feit.HeckeSameLabelSpecializationInputR28.AtOneLabelInput" do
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
  let declaration := `Feit.HeckeSameLabelSpecializationInputR28.AtPositiveLabelInput
  unless declaration.toString == "Feit.HeckeSameLabelSpecializationInputR28.AtPositiveLabelInput" do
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
  for moduleName in #[`Feit.G2PrincipalMultiplicityGroupActionR27, `Feit.CarterGammaDoubledExponentR28, `Feit.HeckeSameLabelSpecializationInputR28] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.normal_generator_commutation_to_hecke
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.normal_generator_commutation_to_hecke
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction_value
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner_value
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner_value
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation_apply
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation_apply
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.multiplicity_invariant
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.multiplicity_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.same_actingUnit
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.same_actingUnit
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.actingUnit_normal_commutes
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.actingUnit_normal_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.same_corrected
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.same_corrected
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.corrected_normal_covariance
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.corrected_normal_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityCorrection_covariance
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityCorrection_covariance
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.doubled_class_weight
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.doubled_class_weight" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.class_weight_involution
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.class_weight_involution" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.scalar_double
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.scalar_double" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
  Lean.Elab.Command.elabCommand (← `(feit_report_type $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterGammaDoubledExponentR28.exists_doubled_exponent
feit_report_type Feit.CarterGammaDoubledExponentR28.exists_doubled_exponent
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation
feit_report_type Feit.G2PrincipalMultiplicityGroupActionR27.heckeLiftUnit
feit_report_type Feit.HeckeSameLabelSpecializationInputR28.PolynomialFamily
feit_report_type Feit.HeckeSameLabelSpecializationInputR28.GenericFamily
feit_report_type Feit.HeckeSameLabelSpecializationInputR28.PositiveFamily
feit_report_type Feit.HeckeSameLabelSpecializationInputR28.SourceScope
feit_report_type Feit.HeckeSameLabelSpecializationInputR28.IntegralModelCompatible
feit_report_type Feit.HeckeSameLabelSpecializationInputR28.AtOneLabelInput
feit_report_type Feit.HeckeSameLabelSpecializationInputR28.AtPositiveLabelInput
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PrincipalMultiplicityGroupActionR27.heckeLiftUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.G2PrincipalMultiplicityGroupActionR27.heckeLiftUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PrincipalMultiplicityGroupActionR27.heckeLiftUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeSameLabelSpecializationInputR28.PolynomialFamily"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeSameLabelSpecializationInputR28.PolynomialFamily
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeSameLabelSpecializationInputR28.PolynomialFamily"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeSameLabelSpecializationInputR28.GenericFamily"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeSameLabelSpecializationInputR28.GenericFamily
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeSameLabelSpecializationInputR28.GenericFamily"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeSameLabelSpecializationInputR28.PositiveFamily"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeSameLabelSpecializationInputR28.PositiveFamily
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeSameLabelSpecializationInputR28.PositiveFamily"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeSameLabelSpecializationInputR28.SourceScope"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeSameLabelSpecializationInputR28.SourceScope
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeSameLabelSpecializationInputR28.SourceScope"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeSameLabelSpecializationInputR28.IntegralModelCompatible"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeSameLabelSpecializationInputR28.IntegralModelCompatible
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeSameLabelSpecializationInputR28.IntegralModelCompatible"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeSameLabelSpecializationInputR28.AtOneLabelInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeSameLabelSpecializationInputR28.AtOneLabelInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeSameLabelSpecializationInputR28.AtOneLabelInput"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeSameLabelSpecializationInputR28.AtPositiveLabelInput"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeSameLabelSpecializationInputR28.AtPositiveLabelInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeSameLabelSpecializationInputR28.AtPositiveLabelInput"
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.normal_generator_commutation_to_hecke
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction_value
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner_value
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation_apply
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.multiplicity_invariant
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.same_actingUnit
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.actingUnit_normal_commutes
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.same_corrected
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.corrected_normal_covariance
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityCorrection_covariance
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.doubled_class_weight
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.doubled_class_weight" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.class_weight_involution
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.class_weight_involution" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterGammaDoubledExponentR28 `Feit.CarterGammaDoubledExponentR28.scalar_double
  unless declaration.toString == "_private.Feit.CarterGammaDoubledExponentR28.0.Feit.CarterGammaDoubledExponentR28.scalar_double" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterGammaDoubledExponentR28.exists_doubled_exponent
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.heckeIntertwinerAction
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityIntertwiner
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation
feit_assert_only_standard_axioms Feit.G2PrincipalMultiplicityGroupActionR27.heckeLiftUnit
feit_assert_only_standard_axioms Feit.HeckeSameLabelSpecializationInputR28.PolynomialFamily
feit_assert_only_standard_axioms Feit.HeckeSameLabelSpecializationInputR28.GenericFamily
feit_assert_only_standard_axioms Feit.HeckeSameLabelSpecializationInputR28.PositiveFamily
feit_assert_only_standard_axioms Feit.HeckeSameLabelSpecializationInputR28.SourceScope
feit_assert_only_standard_axioms Feit.HeckeSameLabelSpecializationInputR28.IntegralModelCompatible
feit_assert_only_standard_axioms Feit.HeckeSameLabelSpecializationInputR28.AtOneLabelInput
feit_assert_only_standard_axioms Feit.HeckeSameLabelSpecializationInputR28.AtPositiveLabelInput
feit_assert_module_axioms Feit.G2PrincipalMultiplicityGroupActionR27
feit_assert_module_axioms Feit.CarterGammaDoubledExponentR28
feit_assert_module_axioms Feit.HeckeSameLabelSpecializationInputR28
