import Feit.AxiomGate
import Feit.E6ZeroOrbitUpperDescentR57

/-! First new-only audit of SAME selected upper descent through the actual original quotient. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_surjective,
      `Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_surjective,
      `Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_square,
      `Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_kernel,
      `Feit.E6ZeroOrbitUpperDescentR57.graph_field_eq,
      `Feit.E6ZeroOrbitUpperDescentR57.exists_same_upper_descent] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroOrbitUpperDescentR57
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_surjective
feit_report_type Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_surjective
#print Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_surjective
feit_report_type Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_surjective
#print Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_square
feit_report_type Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_square
#print Feit.E6ZeroOrbitUpperDescentR57.normalQuotient_square
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_kernel
feit_report_type Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_kernel
#print Feit.E6ZeroOrbitUpperDescentR57.ambientQuotient_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrbitUpperDescentR57.graph_field_eq
feit_report_type Feit.E6ZeroOrbitUpperDescentR57.graph_field_eq
#print Feit.E6ZeroOrbitUpperDescentR57.graph_field_eq
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrbitUpperDescentR57.exists_same_upper_descent
feit_report_type Feit.E6ZeroOrbitUpperDescentR57.exists_same_upper_descent
#print Feit.E6ZeroOrbitUpperDescentR57.exists_same_upper_descent

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroOrbitUpperDescentR57] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"
