import Feit.AxiomGate
import Feit.B3ConnectedRationalRangesR50
import Feit.B3ConnectedOriginalPrincipalR50

/-! First combined new-only audit of the coefficient-field range and
original principal-constituent adapters. The standalone range audit was
never installed or admitted. Both exact mathematical parents must pass first.
Sixteen stored values, twelve limited controls and qualified20k type reports,
two strict module gates and full inventories. Original full Hecke actions,
principal occurrence and field operator applicability remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.B3ConnectedRationalRangesR50.original_range_absolute,
    `Feit.B3ConnectedRationalRangesR50.rationalExtension,
    `Feit.B3ConnectedRationalRangesR50.rationalExtension_restrict,
    `Feit.B3ConnectedRationalRangesR50.complexExtension,
    `Feit.B3ConnectedRationalRangesR50.complexExtension_restrict,
    `Feit.B3ConnectedRationalRangesR50.complexExtension_irreducible,
    `Feit.B3ConnectedRationalRangesR50.upperCharacter,
    `Feit.B3ConnectedRationalRangesR50.upperCharacter_value,
    `Feit.B3ConnectedRationalRangesR50.upperCharacter_field_le,
    `Feit.B3ConnectedRationalRangesR50.upperCharacter_field,
    `Feit.B3ConnectedRationalRangesR50.upperCharacter_inl,
    `Feit.B3ConnectedRationalRangesR50.original_rational_upper,
    `Feit.B3ConnectedOriginalPrincipalR50.coefficient_standard,
    `Feit.B3ConnectedOriginalPrincipalR50.original_range_comparison,
    `Feit.B3ConnectedOriginalPrincipalR50.original_constituent_range,
    `Feit.B3ConnectedOriginalPrincipalR50.original_principal_rational_upper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedRationalRangesR50
feit_assert_module_axioms Feit.B3ConnectedOriginalPrincipalR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.original_range_absolute
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.rationalExtension_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.complexExtension_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.complexExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.upperCharacter_value
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.upperCharacter_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.upperCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.upperCharacter_inl
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedRationalRangesR50.original_rational_upper
feit_report_type Feit.B3ConnectedRationalRangesR50.original_range_absolute
feit_report_type Feit.B3ConnectedRationalRangesR50.rationalExtension_restrict
feit_report_type Feit.B3ConnectedRationalRangesR50.complexExtension_restrict
feit_report_type Feit.B3ConnectedRationalRangesR50.complexExtension_irreducible
feit_report_type Feit.B3ConnectedRationalRangesR50.upperCharacter_value
feit_report_type Feit.B3ConnectedRationalRangesR50.upperCharacter_field_le
feit_report_type Feit.B3ConnectedRationalRangesR50.upperCharacter_field
feit_report_type Feit.B3ConnectedRationalRangesR50.upperCharacter_inl
feit_report_type Feit.B3ConnectedRationalRangesR50.original_rational_upper

feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalPrincipalR50.coefficient_standard
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalPrincipalR50.original_constituent_range
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalPrincipalR50.original_principal_rational_upper
feit_report_type Feit.B3ConnectedOriginalPrincipalR50.coefficient_standard
feit_report_type Feit.B3ConnectedOriginalPrincipalR50.original_constituent_range
feit_report_type Feit.B3ConnectedOriginalPrincipalR50.original_principal_rational_upper

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3ConnectedRationalRangesR50,
      `Feit.B3ConnectedOriginalPrincipalR50] do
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
