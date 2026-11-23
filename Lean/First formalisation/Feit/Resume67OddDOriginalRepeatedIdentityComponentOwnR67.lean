import Feit.AxiomGate
import Feit.OddDOriginalRepeatedIdentityComponentR67

/-! Strict original identity-component application audit. The universal cited
laws and actual reduced-algebraic interpretation remain explicit assumptions;
the final determinant-sign kernel is a deduction. Every module declaration is
inventoried without a namespace filter and every stored value is checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedIdentityComponentR67.line_determinant_injective,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_SO_eq_bot,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_scalar,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_finite,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.natural_SO_finite_index,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.reduced_factor_det_one_iff,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns_kernel_iff,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.factor_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.product_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.ambient_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.original_SO_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.original_identity_component_and_scalar] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedIdentityComponentR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.line_determinant_injective
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.line_determinant_injective
#print Feit.OddDOriginalRepeatedIdentityComponentR67.line_determinant_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.line_SO_eq_bot
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.line_SO_eq_bot
#print Feit.OddDOriginalRepeatedIdentityComponentR67.line_SO_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_scalar
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_scalar
#print Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_finite
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_finite
#print Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_finite
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.line_identity_component
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.line_identity_component
#print Feit.OddDOriginalRepeatedIdentityComponentR67.line_identity_component
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.natural_SO_finite_index
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.natural_SO_finite_index
#print Feit.OddDOriginalRepeatedIdentityComponentR67.natural_SO_finite_index
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO
#print Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.reduced_factor_det_one_iff
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.reduced_factor_det_one_iff
#print Feit.OddDOriginalRepeatedIdentityComponentR67.reduced_factor_det_one_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns_kernel_iff
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns_kernel_iff
#print Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns_kernel_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.factor_identity_component
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.factor_identity_component
#print Feit.OddDOriginalRepeatedIdentityComponentR67.factor_identity_component
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.product_identity_component
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.product_identity_component
#print Feit.OddDOriginalRepeatedIdentityComponentR67.product_identity_component
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.ambient_identity_component
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.ambient_identity_component
#print Feit.OddDOriginalRepeatedIdentityComponentR67.ambient_identity_component
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.original_SO_identity_component
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.original_SO_identity_component
#print Feit.OddDOriginalRepeatedIdentityComponentR67.original_SO_identity_component
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel
#print Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedIdentityComponentR67.original_identity_component_and_scalar
feit_report_type Feit.OddDOriginalRepeatedIdentityComponentR67.original_identity_component_and_scalar
#print Feit.OddDOriginalRepeatedIdentityComponentR67.original_identity_component_and_scalar
#print Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage
#print Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws
#print Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput
#print Feit.OddDOriginalRepeatedIdentityComponentR67.naturalToSpecial
#print Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedIdentityComponentR67.line_determinant_injective,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_SO_eq_bot,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_scalar,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_finite,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.natural_SO_finite_index,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.reduced_factor_det_one_iff,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns_kernel_iff,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.factor_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.product_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.ambient_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.original_SO_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.original_identity_component_and_scalar] do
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
    let target := `Feit.OddDOriginalRepeatedIdentityComponentR67.original_identity_component_and_scalar
    let info ← getConstInfo target
    let required : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd, `A, `ambientGeometry, `factorGeometry,
      `productGeometry, `soGeometry, `laws, `G]
    let forbidden : Array Name := #[`pc, `projection, `hcard, `htotal, `hfixed,
      `hkernel, `hC0, `hcomponent, `hSOcomponent, `hscalar, `hOrder, `hcount,
      `hMatched, `C, `natural, `componentPresentation]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Identity-component telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied outcome binder {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            return (← visit fuel (body.instantiate1 x)).push n
        | .letE .. => throwError "Unexpected outer let in original component application"
        | .mdata _ body => visit fuel body
        | _ =>
          unless e.getAppFn'.isConstOf `And do
            throwError "Expected identity-component and actual scalar conjunction"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          return #[]
    let found ← visit 128 info.type
    unless found.size == 23 do
      throwError "Unexpected original component forall count {found.size}, expected23"
    for n in required do
      unless (found.filter (· == n)).size == 1 do
        throwError "Expected one actual component input {n}"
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
            if #[`Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage, `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws, `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput].contains n then
              let some structureInfo := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact component input structure metadata {n}"
              let some projection := structureInfo.getProjFn? i
                | throwError "Missing exact component input projection {n} index{i}"
              if !found.contains projection then found := found.push projection
              logInfo m!"FEIT_RAW_INPUT_PROJECTION {label}: {n} index={i} name={projection}"
            pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    let main := `Feit.OddDOriginalRepeatedIdentityComponentR67.original_identity_component_and_scalar
    let info ← getConstInfo main
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual main body"
    let types ← constants s!"{main}:TYPE" info.type
    let values ← constants s!"{main}:VALUE" value
    let requiredType : Array Name := #[`Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws, `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput, `Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput,
      `Feit.OddDOriginalRepeatedComponentModelR67.OrthogonalDeterminantDictionary]
    let requiredValue : Array Name := #[`Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO]
    for n in requiredType do
      unless types.contains n do throwError "Missing precise original interpretation input {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing derived component provider {n}"
    if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
      throwError "Unexpected supplied original component presentation"
    logInfo m!"FEIT_COMPONENT_MAIN_PROVIDER_PASS {main}: type={requiredType}; value={requiredValue}"
    for (target, required) in #[(`Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel, #[`Feit.OddDOriginalRepeatedIdentityComponentR67.original_SO_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns_kernel_iff,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.reduced_factor_det_one_iff]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.original_SO_identity_component, #[`Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws.closed_finite_index_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws.matrix_determinant_kernel_closed,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.so_model,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.ambient_matrix,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.natural_SO_finite_index,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.ambient_identity_component]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.ambient_identity_component, #[`Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws.connected_kernel_preimage,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.reduction_regular,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.reduction_kernel_connected,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.reduction_surjective,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.product_identity_component]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.product_identity_component, #[`Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws.product_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.product_model,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.factor_identity_component]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.factor_identity_component, #[`Feit.OddDOriginalRepeatedIdentityComponentR67.line_identity_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws.orthogonal_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.factor_nondegenerate,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.factor_symmetric,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput.factor_matrix]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.line_identity_component, #[`Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws.finite_component,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_finite,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_SO_eq_bot]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_finite, #[`Feit.OddDOriginalRepeatedIdentityComponentR67.line_isometry_scalar,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.line_determinant_injective,
      `Finite.of_injective]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.reduced_factor_det_one_iff, #[(Lean.mkPrivateNameCore `Feit.OddDOriginalRepeatedComponentModelR67 `Feit.OddDOriginalRepeatedComponentModelR67.scalarSign_injective),
      `Feit.OddDOriginalRepeatedComponentModelR67.OrthogonalDeterminantDictionary.determinant]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO, #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.centralSign]),
      (`Feit.OddDOriginalRepeatedIdentityComponentR67.natural_SO_finite_index, #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special,
      `Subgroup.finiteIndex_ker])] do
      let provider ← getConstInfo target
      let some body := provider.value? (allowOpaque := true) | throwError "Missing provider {target}"
      let found ← constants s!"{target}:VALUE" body
      for n in required do
        unless found.contains n do throwError "Missing exact derived provider {n} in {target}"
      logInfo m!"FEIT_COMPONENT_FRAGMENT_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedIdentityComponentR67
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
