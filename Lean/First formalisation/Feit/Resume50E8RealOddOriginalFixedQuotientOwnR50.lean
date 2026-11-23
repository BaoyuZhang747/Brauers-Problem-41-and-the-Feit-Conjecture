import Feit.AxiomGate
import Feit.E8RealOddOriginalFixedQuotientR50

/-! First audit only for the original fixed-normalizer quotient deduction.
The connected-kernel Lang applicability and the remaining original real-odd
joins are separate; no older Lang or quotient proof is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalFixedQuotientR50.fixed,
      `Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection,
      `Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection_apply,
      `Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection_kernel,
      `Feit.E8RealOddOriginalFixedQuotientR50.original_fixed_projection_surjective,
      `Feit.E8RealOddOriginalFixedQuotientR50.originalFixedQuotientEquiv,
      `Feit.E8RealOddOriginalFixedQuotientR50.original_twisted_quotient_identity,
      `Feit.E8RealOddOriginalFixedQuotientR50.original_twisted_fixed_quotient] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalFixedQuotientR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedQuotientR50.original_fixed_projection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedQuotientR50.original_twisted_quotient_identity
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalFixedQuotientR50.original_twisted_fixed_quotient
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.fixed
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection_apply
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.fixedProjection_kernel
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.original_fixed_projection_surjective
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.originalFixedQuotientEquiv
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.original_twisted_quotient_identity
feit_report_type Feit.E8RealOddOriginalFixedQuotientR50.original_twisted_fixed_quotient
set_option pp.proofs true in
#print Feit.E8RealOddOriginalFixedQuotientR50.original_fixed_projection_surjective
set_option pp.proofs true in
#print Feit.E8RealOddOriginalFixedQuotientR50.original_twisted_fixed_quotient
