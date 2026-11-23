import Feit.AxiomGate
import Feit.E8A4OriginalNormalizerQuotientR50

/-! New-only original geometric normalizer quotient audit.
Original algebraic X,T,psi source attachment remains separate.
The canonical and negative-glue audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8A4OriginalNormalizerQuotientR50.intersection,
      `Feit.E8A4OriginalNormalizerQuotientR50.intersectionKernel,
      `Feit.E8A4OriginalNormalizerQuotientR50.normalizerKernel,
      `Feit.E8A4OriginalNormalizerQuotientR50.intersectionKernel_normal,
      `Feit.E8A4OriginalNormalizerQuotientR50.normalizerKernel_normal,
      `Feit.E8A4OriginalNormalizerQuotientR50.originalProjection,
      `Feit.E8A4OriginalNormalizerQuotientR50.original_projection_kernel,
      `Feit.E8A4OriginalNormalizerQuotientR50.original_projection_surjective,
      `Feit.E8A4OriginalNormalizerQuotientR50.originalGeometricQuotientEquiv,
      `Feit.E8A4OriginalNormalizerQuotientR50.original_geometric_quotient_mk,
      `Feit.E8A4OriginalNormalizerQuotientR50.originalNormalizerEquiv,
      `Feit.E8A4OriginalNormalizerQuotientR50.original_normalizer_card,
      `Feit.E8A4OriginalNormalizerQuotientR50.original_normalizer_cyclic,
      `Feit.E8A4OriginalNormalizerQuotientR50.original_every_representative_generates,
      `Feit.E8A4OriginalNormalizerQuotientR50.original_every_representative_order] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalNormalizerQuotientR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerQuotientR50.original_projection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerQuotientR50.original_projection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerQuotientR50.original_geometric_quotient_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerQuotientR50.original_normalizer_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerQuotientR50.original_normalizer_cyclic
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerQuotientR50.original_every_representative_generates
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerQuotientR50.original_every_representative_order
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.intersection
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.intersectionKernel
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.normalizerKernel
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.intersectionKernel_normal
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.normalizerKernel_normal
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.originalProjection
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.original_projection_kernel
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.original_projection_surjective
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.originalGeometricQuotientEquiv
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.original_geometric_quotient_mk
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.originalNormalizerEquiv
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.original_normalizer_card
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.original_normalizer_cyclic
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.original_every_representative_generates
feit_report_type Feit.E8A4OriginalNormalizerQuotientR50.original_every_representative_order
#print Feit.E8A4OriginalNormalizerQuotientR50.original_projection_surjective
#print Feit.E8A4OriginalNormalizerQuotientR50.original_every_representative_generates

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalNormalizerQuotientR50] do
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
