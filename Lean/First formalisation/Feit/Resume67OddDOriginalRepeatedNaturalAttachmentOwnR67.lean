import Feit.AxiomGate
import Feit.OddDOriginalRepeatedNaturalAttachmentR67

/-! Strict audit of the literal natural-matrix centralizer attachment.
The source allocation and original geometric applicability remain explicit.
All stored declarations are mandatory-checked, including private/generated
ones; only intrinsic inductive/constructor/recursor entries lack values.
-/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_matrix,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_central,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_square,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_in_SO,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.reduction_surjective,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_tensor,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_sign,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.embedded_negativeFactors,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction_matrix,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.original_natural_determinant_and_scalar] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedNaturalAttachmentR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_matrix
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_matrix
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_central
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_central
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_central
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_square
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_square
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_in_SO
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_in_SO
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_in_SO
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.reduction_surjective
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.reduction_surjective
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.reduction_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_tensor
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_tensor
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_tensor
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_sign
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_sign
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_sign
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.embedded_negativeFactors
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.embedded_negativeFactors
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.embedded_negativeFactors
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction_matrix
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction_matrix
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedNaturalAttachmentR67.original_natural_determinant_and_scalar
feit_report_type Feit.OddDOriginalRepeatedNaturalAttachmentR67.original_natural_determinant_and_scalar
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.original_natural_determinant_and_scalar
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.orthogonalCentralizer
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.naturalDeterminant
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.naturalSO
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.TensorIndex
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.Factor
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.factorMatrix
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput
#print Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeFactors

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_matrix,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_central,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_square,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_in_SO,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.reduction_surjective,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_tensor,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_sign,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.embedded_negativeFactors,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction_matrix,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.original_natural_determinant_and_scalar] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedNaturalAttachmentR67.original_natural_determinant_and_scalar
    let info ← getConstInfo target
    let required : Array Name := #[`s, `t, `K, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd]
    let forbidden : Array Name := #[`pc, `projection, `hcard, `htotal, `hfixed,
      `hscalar, `hfactor, `hfactorization, `hdet, `hspecial, `hSO, `hcomponent,
      `hOrder, `hcount, `hMatched, `C, `natural]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Natural application telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected outcome or arbitrary-carrier binder {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            return (← visit fuel (body.instantiate1 x)).push n
        | .letE .. => throwError "Unexpected outer let in actual natural application"
        | .mdata _ body => visit fuel body
        | _ =>
          unless e.getAppFn'.isConstOf `And do
            throwError "Expected conjunction of actual determinant/scalar deductions"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          return #[]
    let found ← visit 128 info.type
    unless found.size == 15 do
      throwError "Unexpected original natural forall count {found.size}, expected15"
    for n in required do
      unless (found.filter (· == n)).size == 1 do
        throwError "Expected one actual natural binder {n}"
    logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={found.size}; required={required.size}; outerLets=0"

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
          if fuel == 0 then throwError "Raw scan exceeded65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ => if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj n i body =>
            if n == `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput then
              let some structureInfo := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact tensor input structure metadata {n}"
              let some projection := structureInfo.getProjFn? i
                | throwError "Missing exact tensor input projection {n} index{i}"
              if !found.contains projection then found := found.push projection
              logInfo m!"FEIT_RAW_INPUT_PROJECTION {label}: {n} index={i} name={projection}"
            pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    let main := `Feit.OddDOriginalRepeatedNaturalAttachmentR67.original_natural_determinant_and_scalar
    let info ← getConstInfo main
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual main body"
    let types ← constants s!"{main}:TYPE" info.type
    let values ← constants s!"{main}:VALUE" value
    let requiredType : Array Name := #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.orthogonalCentralizer,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.naturalSO, `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput,
      `Feit.OddDOriginalRepeatedComponentModelR67.OrthogonalDeterminantDictionary]
    let requiredValue : Array Name := #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_sign,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction_matrix, `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector]
    for n in requiredType do
      unless types.contains n do throwError "Missing exact actual matrix input {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing derived natural provider {n}"
    if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
      throwError "Unexpected supplied original component presentation"
    logInfo m!"FEIT_NATURAL_MAIN_PROVIDER_PASS {main}: type={requiredType}; value={requiredValue}"
    for (target, required) in #[
      (`Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_tensor,
        #[`Feit.WeightedUnipotentSpecialLinearR2.det_one_add_of_isNilpotent,
          `Feit.DependentBlockDiagonalDetR6.det_blockDiagonal,
          `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.section_eq,
          `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.radical_unipotent,
          `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.tensor_matrix]),
      (`Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction,
        #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.embedded_negativeFactors,
          `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.section_eq]),
      (`Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector,
        #[`Feit.OddDOriginalRepeatedComponentModelR67.scalar_minus_identity_signs,
          `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_reduction_matrix])
    ] do
      let provider ← getConstInfo target
      let some body := provider.value? (allowOpaque := true) | throwError "Missing provider {target}"
      let found ← constants s!"{target}:VALUE" body
      for n in required do
        unless found.contains n do throwError "Missing literal derived provider {n} in {target}"
      logInfo m!"FEIT_NATURAL_FRAGMENT_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedNaturalAttachmentR67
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
