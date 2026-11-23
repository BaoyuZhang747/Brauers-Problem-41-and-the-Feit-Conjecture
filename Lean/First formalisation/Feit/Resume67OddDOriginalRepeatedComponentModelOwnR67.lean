import Feit.AxiomGate
import Feit.OddDOriginalRepeatedComponentModelR67

/-! Strict source-only own for the repeated tensor/scalar/central quotient draft.
Every selected theorem has a full stored type/body report and direct-conclusion
control. Every declaration, including private/generated structures/projections,
is inventoried without filtering. Only intrinsic inductive/constructor/recursor
entries may lack stored values. This checker does not populate geometric input
interfaces or register the new source. Original applicability remains explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedComponentModelR67.multiplicity,
      `Feit.OddDOriginalRepeatedComponentModelR67.tensor_determinant,
      `Feit.OddDOriginalRepeatedComponentModelR67.scalar_minus_identity_signs,
      `Feit.OddDOriginalRepeatedComponentModelR67.tensor_product_determinant,
      `Feit.OddDOriginalRepeatedComponentModelR67.special_iff_determinant_one,
      `Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_surjective,
      `Feit.OddDOriginalRepeatedComponentModelR67.special_scalar_sign,
      `Feit.OddDOriginalRepeatedComponentModelR67.determinantSigns_field,
      `Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_field,
      `Feit.OddDOriginalRepeatedComponentModelR67.componentProjection_kernel,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_apply_delta,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_surjective,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_kernel,
      `Feit.OddDOriginalRepeatedComponentModelR67.constructed_component_input,
      `Feit.OddDOriginalRepeatedComponentModelR67.tensor_component_input,
      `Feit.OddDOriginalRepeatedComponentModelR67.all_class_twisted_inputs] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalRepeatedComponentModelR67
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.multiplicity
#print Feit.OddDOriginalRepeatedComponentModelR67.multiplicity
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.tensor_determinant
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.tensor_determinant
#print Feit.OddDOriginalRepeatedComponentModelR67.tensor_determinant
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.scalar_minus_identity_signs
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.scalar_minus_identity_signs
#print Feit.OddDOriginalRepeatedComponentModelR67.scalar_minus_identity_signs
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.tensor_product_determinant
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.tensor_product_determinant
#print Feit.OddDOriginalRepeatedComponentModelR67.tensor_product_determinant
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.special_iff_determinant_one
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.special_iff_determinant_one
#print Feit.OddDOriginalRepeatedComponentModelR67.special_iff_determinant_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_surjective
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_surjective
#print Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.special_scalar_sign
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.special_scalar_sign
#print Feit.OddDOriginalRepeatedComponentModelR67.special_scalar_sign
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.determinantSigns_field
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.determinantSigns_field
#print Feit.OddDOriginalRepeatedComponentModelR67.determinantSigns_field
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_field
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_field
#print Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_field
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.componentProjection_kernel
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.componentProjection_kernel
#print Feit.OddDOriginalRepeatedComponentModelR67.componentProjection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.signProjection_apply_delta
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.signProjection_apply_delta
#print Feit.OddDOriginalRepeatedComponentModelR67.signProjection_apply_delta
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.signProjection_surjective
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.signProjection_surjective
#print Feit.OddDOriginalRepeatedComponentModelR67.signProjection_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.signProjection_kernel
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.signProjection_kernel
#print Feit.OddDOriginalRepeatedComponentModelR67.signProjection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.constructed_component_input
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.constructed_component_input
#print Feit.OddDOriginalRepeatedComponentModelR67.constructed_component_input
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.tensor_component_input
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.tensor_component_input
#print Feit.OddDOriginalRepeatedComponentModelR67.tensor_component_input
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedComponentModelR67.all_class_twisted_inputs
feit_report_type Feit.OddDOriginalRepeatedComponentModelR67.all_class_twisted_inputs
#print Feit.OddDOriginalRepeatedComponentModelR67.all_class_twisted_inputs

#print Feit.OddDOriginalRepeatedComponentModelR67.OrthogonalDeterminantDictionary
#print Feit.OddDOriginalRepeatedComponentModelR67.PublishedTensorReduction
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedComponentModelR67.multiplicity,
      `Feit.OddDOriginalRepeatedComponentModelR67.tensor_determinant,
      `Feit.OddDOriginalRepeatedComponentModelR67.scalar_minus_identity_signs,
      `Feit.OddDOriginalRepeatedComponentModelR67.tensor_product_determinant,
      `Feit.OddDOriginalRepeatedComponentModelR67.special_iff_determinant_one,
      `Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_surjective,
      `Feit.OddDOriginalRepeatedComponentModelR67.special_scalar_sign,
      `Feit.OddDOriginalRepeatedComponentModelR67.determinantSigns_field,
      `Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_field,
      `Feit.OddDOriginalRepeatedComponentModelR67.componentProjection_kernel,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_apply_delta,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_surjective,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_kernel,
      `Feit.OddDOriginalRepeatedComponentModelR67.constructed_component_input,
      `Feit.OddDOriginalRepeatedComponentModelR67.tensor_component_input,
      `Feit.OddDOriginalRepeatedComponentModelR67.all_class_twisted_inputs] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"


-- The actual matrix-bound application has no supplied pc/card/total/fixedness.
run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedComponentModelR67.tensor_component_input
    let info ← getConstInfo target
    let required : Array Name := #[`s, `t, `K, `R, `matrix, `bits, `C, `reduce, `D,
      `Q, `L, `z, `hz2, `F, `hFz, `sigma, `h2, `hfield, `hscalar]
    let forbidden : Array Name := #[`pc, `projection, `hcard, `hCard, `htotal, `hTotal,
      `hfixed, `hFixed, `hdelta, `hOrder, `hcount, `hMatched]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Tensor application telescope exceeded 128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected target-outcome input {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            return (← visit fuel (body.instantiate1 x)).push n
        | .letE .. => throwError "Unexpected outer let in original tensor application"
        | .mdata _ body => visit fuel body
        | _ =>
          unless e.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput do
            throwError "Unexpected original tensor terminal result"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          return #[]
    let found ← visit 128 info.type
    unless found.size == 22 do
      throwError "Unexpected original tensor forall count {found.size}, expected22"
    for n in required do
      unless (found.filter (· == n)).size == 1 do
        throwError "Expected one actual tensor binder {n}"
    logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={found.size}; required={required.size}; outerLets=0"
-- Raw provider checks, without unfolding, prove required applications occur.
run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then
            throwError "Raw constant scan exceeded 65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ => if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj _ _ body => pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found

    let target := `Feit.OddDOriginalRepeatedComponentModelR67.tensor_component_input
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing tensor application body"
    let types ← constants s!"{target}:TYPE" info.type
    let values ← constants s!"{target}:VALUE" value
    let requiredType : Array Name := #[
      `Feit.OddDOriginalRepeatedComponentModelR67.OrthogonalDeterminantDictionary,
      `Feit.OddDOriginalRepeatedComponentModelR67.PublishedTensorReduction,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput]
    let requiredValue : Array Name := #[
      `Feit.OddDOriginalRepeatedComponentModelR67.constructed_component_input,
      `Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_surjective,
      `Feit.OddDOriginalRepeatedComponentModelR67.special_scalar_sign,
      `Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_field]
    for n in requiredType do
      unless types.contains n do throwError "Missing actual input type {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing derived original provider {n}"
    logInfo m!"FEIT_TENSOR_COMPONENT_PROVIDER_PASS {target}: type={requiredType}; value={requiredValue}"
run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedComponentModelR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    else
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Missing mandatory stored value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
