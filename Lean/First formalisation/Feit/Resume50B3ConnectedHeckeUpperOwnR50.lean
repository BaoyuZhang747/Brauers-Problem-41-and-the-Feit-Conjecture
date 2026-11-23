import Feit.AxiomGate
import Feit.B3ConnectedOriginalHeckeDescentR50
import Feit.B3ConnectedOriginalHeckeFieldR50
import Feit.B3ConnectedOriginalHeckeUpperR50

/-! First new-only audit of the original Hecke descent, field commutant
and final rational upper. The already audited positive splitting and earlier
matrix/model consumers are reused without replay. The full complex original
HL map, literal three averages, standard B1 x B2 matrix, positive parameter,
and actual occurrence remain precise source applications. Direct controls
and bounded reports are limited diagnostics, separate from those obligations.
Serialized values and complete new module gates/inventories are exact. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3ConnectedOriginalHeckeDescentR50.originalCoefficientMap,
    `Feit.B3ConnectedOriginalHeckeDescentR50.originalCoefficientMap_injective,
    `Feit.B3ConnectedOriginalHeckeDescentR50.original_generator_comparison,
    `Feit.B3ConnectedOriginalHeckeDescentR50.original_quadratic,
    `Feit.B3ConnectedOriginalHeckeDescentR50.original_braid,
    `Feit.B3ConnectedOriginalHeckeDescentR50.originalHeckeEquiv,
    `Feit.B3ConnectedOriginalHeckeDescentR50.originalHeckeEquiv_generator,
    `Feit.B3ConnectedOriginalHeckeFieldR50.original_full_commutant,
    `Feit.B3ConnectedOriginalHeckeUpperR50.original_principal_rational_upper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalHeckeDescentR50
feit_assert_module_axioms Feit.B3ConnectedOriginalHeckeFieldR50
feit_assert_module_axioms Feit.B3ConnectedOriginalHeckeUpperR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeDescentR50.originalCoefficientMap
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeDescentR50.originalCoefficientMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeDescentR50.original_generator_comparison
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeDescentR50.original_quadratic
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeDescentR50.original_braid
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeDescentR50.originalHeckeEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeDescentR50.originalHeckeEquiv_generator
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeFieldR50.original_full_commutant
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHeckeUpperR50.original_principal_rational_upper
feit_report_type Feit.B3ConnectedOriginalHeckeDescentR50.originalCoefficientMap
feit_report_type Feit.B3ConnectedOriginalHeckeDescentR50.originalCoefficientMap_injective
feit_report_type Feit.B3ConnectedOriginalHeckeDescentR50.original_generator_comparison
feit_report_type Feit.B3ConnectedOriginalHeckeDescentR50.original_quadratic
feit_report_type Feit.B3ConnectedOriginalHeckeDescentR50.original_braid
feit_report_type Feit.B3ConnectedOriginalHeckeDescentR50.originalHeckeEquiv
feit_report_type Feit.B3ConnectedOriginalHeckeDescentR50.originalHeckeEquiv_generator
feit_report_type Feit.B3ConnectedOriginalHeckeFieldR50.original_full_commutant
feit_report_type Feit.B3ConnectedOriginalHeckeUpperR50.original_principal_rational_upper
#print Feit.B3ConnectedOriginalHeckeDescentR50.originalCoefficientMap
#print Feit.B3ConnectedOriginalHeckeDescentR50.originalHeckeEquiv

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3ConnectedOriginalHeckeDescentR50,
    `Feit.B3ConnectedOriginalHeckeFieldR50,
    `Feit.B3ConnectedOriginalHeckeUpperR50] do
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
