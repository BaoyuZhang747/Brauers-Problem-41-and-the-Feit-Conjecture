import Feit.AxiomGate
import Feit.OddDOriginalRepeatedProjectiveCentralizerR67

/-! Strict SAME-matrix projective centralizer audit. Uniform LS background
and actual original Spin/adjoint interpretation remain explicit inputs. The
centralizer onto map and its scalar kernel are derived, not supplied.
Every declaration of the target module is inventoried without a namespace filter;
all stored values are checked, including generated declarations. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_injective,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv_matrix,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar_square,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientScalar_square,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_scalar,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_matrix,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_and_kernel] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalRepeatedProjectiveCentralizerR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_injective
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_injective
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv_matrix
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv_matrix
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar_square
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar_square
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientScalar_square
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientScalar_square
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientScalar_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_scalar
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_scalar
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_matrix
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_matrix
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_and_kernel
feit_report_type Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_and_kernel
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_and_kernel
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.centralizerMap
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientScalar
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ProjectiveAmbient
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientProjection
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ProjectiveCentralizer
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.CentralCoverLanguage
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw
#print Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_injective,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv_matrix,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar_square,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientScalar_square,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_scalar,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_matrix,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_and_kernel] do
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
    let target := `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_and_kernel
    let info ← getConstInfo target
    let required : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `Spin, `spinGeometry,
      `soGeometry, `adjointGeometry, `piSO, `uSpin, `law, `S]
    let forbidden : Array Name := #[`pc, `hcard, `htotal, `hfixed, `hkernel,
      `hcentralizer_onto, `hprojective_onto, `hequiv, `hScalarKernel, `hMatched,
      `hz, `hC0, `hcomponent, `componentPresentation]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Projective-centralizer telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied outcome binder {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            return (← visit fuel (body.instantiate1 x)).push n
        | .letE .. => throwError "Unexpected outer let in original projective application"
        | .mdata _ body => visit fuel body
        | _ =>
          unless e.getAppFn'.isConstOf `And do
            throwError "Expected actual centralizer onto and scalar-kernel conjunction"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          return #[]
    let found ← visit 128 info.type
    unless found.size == 30 do
      throwError "Unexpected original projective forall count {found.size}, expected30"
    for n in required do
      unless (found.filter (· == n)).size == 1 do
        throwError "Expected one actual projective input {n}"
    logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={found.size}; required={required.size}; outerLets=0"

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedProjectiveCentralizerR67
        | throwError "Missing exact generated-helper module"
      let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
        | throwError "Missing exact generated-helper module data"
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw scan exceeded65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ =>
            if !found.contains n then found := found.push n
            if auxiliaryPrefix != .anonymous && n != auxiliaryPrefix && auxiliaryPrefix.isPrefixOf n then
              unless expandedHelpers.contains n do
                if expandedHelpers.size >= 128 then
                  throwError "Generated-helper scan exceeded128 names at {label}"
                unless moduleData.constNames.contains n do
                  throwError "Generated helper is outside exact target module: {n}"
                let helper ← getConstInfo n
                let some helperValue := helper.value? (allowOpaque := true)
                  | throwError "Missing stored generated-helper value {n}"
                unless !helper.type.hasSorry && !helper.type.hasSyntheticSorry &&
                    !helper.type.hasMVar && !helper.type.hasFVar &&
                    !helperValue.hasSorry && !helperValue.hasSyntheticSorry &&
                    !helperValue.hasMVar && !helperValue.hasFVar do
                  throwError "Generated helper contains a placeholder: {n}"
                expandedHelpers := expandedHelpers.push n
                pending := helperValue :: pending
                logInfo m!"FEIT_RAW_GENERATED_HELPER_VALUE {label}: {n}: {helperValue}"
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj n i body =>
            if #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.CentralCoverLanguage, `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw, `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput].contains n then
              let some structureInfo := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact central-cover input structure metadata {n}"
              let some projection := structureInfo.getProjFn? i
                | throwError "Missing exact central-cover input projection {n} index{i}"
              if !found.contains projection then found := found.push projection
              logInfo m!"FEIT_RAW_INPUT_PROJECTION {label}: {n} index={i} name={projection}"
            pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_GENERATED_HELPERS {label}: {expandedHelpers}"
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    let main := `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_and_kernel
    let info ← getConstInfo main
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual main body"
    let types ← constants s!"{main}:TYPE" info.type
    let values ← constants s!"{main}:VALUE" value
    let requiredType : Array Name := #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.CentralCoverLanguage,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.negativeIdentity_mem_naturalSO,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput,
      `Feit.OddDOriginalRepeatedComponentModelR67.OrthogonalDeterminantDictionary,
      `Feit.OddDOriginalRepeatedComponentModelR67.scalarKernel,
      `Feit.AllCharacteristicCayleyR2.cayley]
    let requiredValue : Array Name := #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel]
    for n in requiredType do
      unless types.contains n do throwError "Missing precise original interpretation input {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing derived centralizer provider {n}"
    if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
      throwError "Unexpected supplied original component presentation"
    logInfo m!"FEIT_PROJECTIVE_MAIN_PROVIDER_PASS {main}: type={requiredType}; value={requiredValue}"
    for (target, required) in #[(`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff, #[`Feit.AllCharacteristicCayleyR2.uncayley_conjugate,
      `Feit.AllCharacteristicCayleyR2.cayley_conjugate,
      `Feit.AllCharacteristicCayleyR2.uncayley_cayley,
      `Feit.AllCharacteristicCayleyR2.cayley_nilpotent]),
      (`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv, #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient]),
      (`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar, #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_central]),
      (`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalScalar_square, #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_square]),
      (`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap, #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.centralizerMap,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientProjection]),
      (`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel, #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.naturalToAmbient_injective,
      `QuotientGroup.eq_one_iff]),
      (`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective, #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw.centralizer_image,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.simple_sc,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.spin_to_SO_onto,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.spin_to_adjoint_regular,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.spin_to_adjoint_central,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.unipotent,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.lift_eq,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.originalCentralizerEquiv,
      `QuotientGroup.mk'_surjective])] do
      let provider ← getConstInfo target
      let some body := provider.value? (allowOpaque := true) | throwError "Missing provider {target}"
      let found ← constants s!"{target}:VALUE" body target
      for n in required do
        unless found.contains n do throwError "Missing exact derived provider {n} in {target}"
      logInfo m!"FEIT_PROJECTIVE_FRAGMENT_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedProjectiveCentralizerR67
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
