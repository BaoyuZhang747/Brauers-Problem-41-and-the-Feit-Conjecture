import Feit.AxiomGate
import Feit.E8RealOddOriginalInductionR50
import Feit.E8RealOddOriginalLangFixedR50

/-! First audit for the original inertia/induction and same-model Lang
application consumers only. The prior fixed-quotient module is already audited.
Canonical Jordan labels and original algebraic source applicability remain
separate. No older induction, Lang or central-twist proof is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalInductionR50.beta,
      `Feit.E8RealOddOriginalInductionR50.beta_character,
      `Feit.E8RealOddOriginalInductionR50.original_inertia,
      `Feit.E8RealOddOriginalInductionR50.original_outside_separation,
      `Feit.E8RealOddOriginalInductionR50.exists_original_induced,
      `Feit.E8RealOddOriginalLangFixedR50.original_kernel_lang,
      `Feit.E8RealOddOriginalLangFixedR50.original_fixed_normalizer_quotient,
      `Feit.E8RealOddOriginalLangFixedR50.original_twisted_fixed_normalizer_quotient] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalInductionR50
feit_assert_module_axioms Feit.E8RealOddOriginalLangFixedR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalInductionR50.beta_character
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalInductionR50.original_inertia
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalInductionR50.original_outside_separation
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalInductionR50.exists_original_induced
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalLangFixedR50.original_kernel_lang
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalLangFixedR50.original_fixed_normalizer_quotient
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalLangFixedR50.original_twisted_fixed_normalizer_quotient
feit_report_type Feit.E8RealOddOriginalInductionR50.beta
feit_report_type Feit.E8RealOddOriginalInductionR50.beta_character
feit_report_type Feit.E8RealOddOriginalInductionR50.original_inertia
feit_report_type Feit.E8RealOddOriginalInductionR50.original_outside_separation
feit_report_type Feit.E8RealOddOriginalInductionR50.exists_original_induced
feit_report_type Feit.E8RealOddOriginalLangFixedR50.original_kernel_lang
feit_report_type Feit.E8RealOddOriginalLangFixedR50.original_fixed_normalizer_quotient
feit_report_type Feit.E8RealOddOriginalLangFixedR50.original_twisted_fixed_normalizer_quotient
set_option pp.proofs true in
#print Feit.E8RealOddOriginalInductionR50.original_inertia
set_option pp.proofs true in
#print Feit.E8RealOddOriginalLangFixedR50.original_twisted_fixed_normalizer_quotient
