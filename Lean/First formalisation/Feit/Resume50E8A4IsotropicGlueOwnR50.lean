import Feit.AxiomGate
import Feit.E8A4OriginalIsotropicGlueR50
import Feit.E8A4OriginalIntegralGlueR50

/-! First new-only audit of the discriminant-plane slope deduction and the
retained integral-form connection. Original E8 form identification and
index-five/nonzero-image attachments remain separate.
Limited controls do not establish source applicability; printed types may
elide. Serialized values and the complete module, including finite field
arithmetic helpers, are checked without replaying retained lattice proofs. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8A4OriginalIsotropicGlueR50.slopeLine,
    `Feit.E8A4OriginalIsotropicGlueR50.original_line_generated,
    `Feit.E8A4OriginalIsotropicGlueR50.original_isotropic_subgroup,
    `Feit.E8A4OriginalIsotropicGlueR50.original_lattice_preimage,
    `Feit.E8A4OriginalIntegralGlueR50.original_integral_isotropy,
    `Feit.E8A4OriginalIntegralGlueR50.original_integral_lattice_preimage] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalIsotropicGlueR50
feit_assert_module_axioms Feit.E8A4OriginalIntegralGlueR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalIsotropicGlueR50.original_line_generated
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalIsotropicGlueR50.original_isotropic_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalIsotropicGlueR50.original_lattice_preimage
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalIntegralGlueR50.original_integral_isotropy
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalIntegralGlueR50.original_integral_lattice_preimage
feit_report_type Feit.E8A4OriginalIntegralGlueR50.original_integral_isotropy
feit_report_type Feit.E8A4OriginalIntegralGlueR50.original_integral_lattice_preimage
feit_report_type Feit.E8A4OriginalIsotropicGlueR50.original_line_generated
feit_report_type Feit.E8A4OriginalIsotropicGlueR50.original_isotropic_subgroup
feit_report_type Feit.E8A4OriginalIsotropicGlueR50.original_lattice_preimage
#print Feit.E8A4OriginalIsotropicGlueR50.slopeLine

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalIsotropicGlueR50,
    `Feit.E8A4OriginalIntegralGlueR50] do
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
