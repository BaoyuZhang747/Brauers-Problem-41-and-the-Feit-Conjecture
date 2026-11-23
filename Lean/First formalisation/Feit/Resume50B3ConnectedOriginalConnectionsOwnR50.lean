import Feit.AxiomGate
import Feit.B3ConnectedOriginalSeriesR50
import Feit.B3ConnectedOriginalGeometryR50
import Feit.B3ConnectedOriginalFieldR50
import Feit.B3ConnectedOriginalFamilyR50
import Feit.B3ConnectedOriginalPrincipalModelR50
import Feit.B3ConnectedOriginalCuspidalResponseR50

/-! New-only six-module connected-family connection audit. 26 exact selected values, 18 limited direct controls, six module gates/inventories and bounded type reports. All six mathematical parents must actually pass before first admission. ROOT RationalRanges/OriginalPrincipal have their own first audit and are excluded. Original source applicability and whole proposition remain separate; deep print elisions are qualified. No inherited proof replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3ConnectedOriginalSeriesR50.Label, `Feit.B3ConnectedOriginalSeriesR50.principalLabel, `Feit.B3ConnectedOriginalSeriesR50.cuspidalLabel, `Feit.B3ConnectedOriginalSeriesR50.principalLabel_injective, `Feit.B3ConnectedOriginalSeriesR50.cuspidalLabel_injective, `Feit.B3ConnectedOriginalSeriesR50.label_cases, `Feit.B3ConnectedOriginalSeriesR50.selectedSeries, `Feit.B3ConnectedOriginalSeriesR50.translatedSeries, `Feit.B3ConnectedOriginalSeriesR50.original_series_disjoint, `Feit.B3ConnectedOriginalSeriesR50.original_series_twist, `Feit.B3ConnectedOriginalSeriesR50.original_restrictions, `Feit.B3ConnectedOriginalSeriesR50.original_inflated_twelve, `Feit.B3ConnectedOriginalGeometryR50.parameterMatrix, `Feit.B3ConnectedOriginalGeometryR50.parameter_trace, `Feit.B3ConnectedOriginalGeometryR50.parameter_field_fixed, `Feit.B3ConnectedOriginalGeometryR50.original_not_conjugate, `Feit.B3ConnectedOriginalGeometryR50.original_classes_distinct, `Feit.B3ConnectedOriginalFieldR50.original_full_commutant, `Feit.B3ConnectedOriginalFamilyR50.original_occurrence_iff, `Feit.B3ConnectedOriginalFamilyR50.original_family_twelve, `Feit.B3ConnectedOriginalPrincipalModelR50.originalComplexAlgebra, `Feit.B3ConnectedOriginalPrincipalModelR50.original_complex_action, `Feit.B3ConnectedOriginalPrincipalModelR50.original_principal_upper, `Feit.B3ConnectedOriginalCuspidalResponseR50.originalTwistedPullback, `Feit.B3ConnectedOriginalCuspidalResponseR50.original_twisted_pullback_return, `Feit.B3ConnectedOriginalCuspidalResponseR50.original_induced_same_return] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalSeriesR50
feit_assert_module_axioms Feit.B3ConnectedOriginalGeometryR50
feit_assert_module_axioms Feit.B3ConnectedOriginalFieldR50
feit_assert_module_axioms Feit.B3ConnectedOriginalFamilyR50
feit_assert_module_axioms Feit.B3ConnectedOriginalPrincipalModelR50
feit_assert_module_axioms Feit.B3ConnectedOriginalCuspidalResponseR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalSeriesR50.principalLabel_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalSeriesR50.cuspidalLabel_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalSeriesR50.label_cases
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalSeriesR50.original_series_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalSeriesR50.original_series_twist
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalSeriesR50.original_restrictions
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalSeriesR50.original_inflated_twelve
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalGeometryR50.parameter_trace
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalGeometryR50.parameter_field_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalGeometryR50.original_not_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalGeometryR50.original_classes_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalFieldR50.original_full_commutant
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalFamilyR50.original_occurrence_iff
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalFamilyR50.original_family_twelve
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalPrincipalModelR50.original_complex_action
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalPrincipalModelR50.original_principal_upper
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalCuspidalResponseR50.original_twisted_pullback_return
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalCuspidalResponseR50.original_induced_same_return
feit_report_type Feit.B3ConnectedOriginalSeriesR50.original_inflated_twelve
feit_report_type Feit.B3ConnectedOriginalGeometryR50.original_classes_distinct
feit_report_type Feit.B3ConnectedOriginalFieldR50.original_full_commutant
feit_report_type Feit.B3ConnectedOriginalFamilyR50.original_family_twelve
feit_report_type Feit.B3ConnectedOriginalPrincipalModelR50.original_principal_upper
feit_report_type Feit.B3ConnectedOriginalCuspidalResponseR50.original_induced_same_return
run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3ConnectedOriginalSeriesR50, `Feit.B3ConnectedOriginalGeometryR50, `Feit.B3ConnectedOriginalFieldR50, `Feit.B3ConnectedOriginalFamilyR50, `Feit.B3ConnectedOriginalPrincipalModelR50, `Feit.B3ConnectedOriginalCuspidalResponseR50] do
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
