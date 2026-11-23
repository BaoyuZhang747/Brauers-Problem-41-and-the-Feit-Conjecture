import Feit.AxiomGate
import Feit.EvenDOriginalBranchEmbeddingR46
import Feit.EvenDOriginalEmbeddedFibreR46
import Feit.EvenDOriginalConjugatedSeriesR46
import Feit.EvenDOriginalCommonNormalR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

/-! Four NEW original branch/embedded-fibre/series/common-normal modules.
Thirteen selected serialized propositions and limited direct-premise controls;
four module gates and inventories, three qualified type reports. Existing
common-fibre transport audits are not repeated. Printed reports may elide;
serialized type/value/axiom controls remain independent of printing limits.
Actual branch/source applicability and whole manuscript credit remain separate. -/

run_cmd do
  for declaration in #[`Feit.EvenDOriginalBranchEmbeddingR46.action_injective,
      `Feit.EvenDOriginalBranchEmbeddingR46.embedding_injective,
      `Feit.EvenDOriginalBranchEmbeddingR46.original_normal_image,
      `Feit.EvenDOriginalEmbeddedFibreR46.fibreMap_bijective,
      `Feit.EvenDOriginalEmbeddedFibreR46.normal_product,
      `Feit.EvenDOriginalEmbeddedFibreR46.exists_embedded_virtual,
      `Feit.EvenDOriginalConjugatedSeriesR46.transported_signed,
      `Feit.EvenDOriginalConjugatedSeriesR46.transported_original_source,
      `Feit.EvenDOriginalCommonNormalR46.normalPoint_injective,
      `Feit.EvenDOriginalCommonNormalR46.normal_conjugation,
      `Feit.EvenDOriginalCommonNormalR46.upper_invariant,
      `Feit.EvenDOriginalCommonNormalR46.original_normal_coordinates,
      `Feit.EvenDOriginalCommonNormalR46.original_upper_transport] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalBranchEmbeddingR46
feit_assert_module_axioms Feit.EvenDOriginalEmbeddedFibreR46
feit_assert_module_axioms Feit.EvenDOriginalConjugatedSeriesR46
feit_assert_module_axioms Feit.EvenDOriginalCommonNormalR46

feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalBranchEmbeddingR46.action_injective
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalBranchEmbeddingR46.embedding_injective
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalBranchEmbeddingR46.original_normal_image
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalEmbeddedFibreR46.fibreMap_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalEmbeddedFibreR46.normal_product
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalEmbeddedFibreR46.exists_embedded_virtual
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalConjugatedSeriesR46.transported_signed
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalConjugatedSeriesR46.transported_original_source
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonNormalR46.normalPoint_injective
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonNormalR46.normal_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonNormalR46.upper_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonNormalR46.original_normal_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalCommonNormalR46.original_upper_transport

feit_report_type Feit.EvenDOriginalBranchEmbeddingR46.original_normal_image
feit_report_type Feit.EvenDOriginalEmbeddedFibreR46.exists_embedded_virtual
feit_report_type Feit.EvenDOriginalCommonNormalR46.original_upper_transport

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalBranchEmbeddingR46,
      `Feit.EvenDOriginalEmbeddedFibreR46,
      `Feit.EvenDOriginalConjugatedSeriesR46,
      `Feit.EvenDOriginalCommonNormalR46] do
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
