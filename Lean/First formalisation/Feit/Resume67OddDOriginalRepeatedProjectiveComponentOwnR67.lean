import Feit.AxiomGate
import Feit.OddDOriginalRepeatedProjectiveComponentR67

/-! Strict original geometric-component presentation audit. The stored Normal instance
must be a derived original theorem application, and the existential map must
target the literal quotient by the actual geometric component. All generated
module values remain checked; no source-model inhabitant is inferred. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.naturalToSpecial_surjective,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_signs_surjective,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_scalar_sign,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv_apply,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_scalar_component_image,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv_apply,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalRepeatedProjectiveComponentR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.naturalToSpecial_surjective
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.naturalToSpecial_surjective
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.naturalToSpecial_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_signs_surjective
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_signs_surjective
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_signs_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_scalar_sign
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_scalar_sign
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_scalar_sign
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv_apply
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv_apply
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.original_scalar_component_image
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.original_scalar_component_image
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.original_scalar_component_image
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv_apply
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv_apply
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation
feit_report_type Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.PublishedComponentImageLaw
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.OriginalProjectiveGeometry
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv
#print Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.naturalToSpecial_surjective,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_signs_surjective,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_scalar_sign,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv_apply,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_scalar_component_image,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv_apply,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation] do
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
    let target := `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation
    let info ← getConstInfo target
    let required : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `Spin, `spinGeometry,
      `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `coverLaw, `S,
      `ambientGeometry, `factorGeometry, `productGeometry, `soGeometry,
      `componentLaws, `G, `targetGeometry, `imageLaw, `T]
    let forbidden : Array Name := #[`pc, `hcard, `htotal, `hfixed, `hkernel,
      `hcentralizer_onto, `hprojective_onto, `hequiv, `hScalarKernel, `hMatched,
      `hz, `hC0, `hcomponent, `hNormal, `componentPresentation]
    let getInput (inputs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      for (m, x) in inputs do
        if m == n then return x
      throwError "Missing stored original input {n}"
    let homApplication (e : Expr) : MetaM (Expr × Expr) := do
      let args := e.getAppArgs
      unless e.getAppFn'.isConstOf `DFunLike.coe && args.size >= 2 do
        throwError "Expected literal bundled hom application, got {e}"
      return (args[args.size - 2]!, args[args.size - 1]!)
    let sameComponent (e A target : Expr) : MetaM Unit := do
      let args := e.getAppArgs
      unless args.size > 0 && args.back! == target do
        throwError "Wrong actual component target {e}"
      let fn := e.getAppFn'
      if fn.isConstOf `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.component then
        unless args.contains A do throwError "Wrong component interpretation language"
      else
        match fn with
        | .proj n i body =>
          unless n == `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage && body == A do
            throwError "Wrong component projection body"
          let some si := Lean.getStructureInfo? (← getEnv) n | throwError "Missing component metadata"
          unless si.getProjFn? i == some `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.component do
            throwError "Wrong algebraic language projection"
        | _ => throwError "Expected exact actual component projection"
    let checkNormal (inputs : Array (Name × Expr)) (value : Expr) : MetaM Unit := do
      unless value.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal do
        throwError "The quotient Normal instance is not the derived original theorem"
      let ty ← inferType value
      unless ty.getAppFn'.isConstOf `Subgroup.Normal do
        throwError "Derived instance has the wrong Normal type"
      sameComponent ty.getAppArgs.back! (← getInput inputs `A) (← getInput inputs `targetGeometry)
      let args := value.getAppArgs
      unless args.size == 39 do throwError "Derived Normal application has wrong argument count"
      for m in required do
        let expected ← getInput inputs m
        unless (args.filter (· == expected)).size == 1 do
          throwError "Derived Normal proof changed original argument {m}"
      logInfo m!"FEIT_STORED_DERIVED_NORMAL_VALUE {target}: {ty} := {value}"
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array (Name × Expr)) (lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Component telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied original outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            visit fuel (body.instantiate1 x) (inputs.push (n,x)) lets
        | .mdata _ body => visit fuel body inputs lets
        | .letE _ _ _ _ _ =>
          throwError "Unexpected outer let in observed inlined original component type"
        | _ =>
          unless inputs.size == 39 && lets == 0 do
            throwError "Expected39 original inputs and0 outer lets; got{inputs.size}/{lets}"
          for m in required do
            unless (inputs.filter (fun p => p.1 == m)).size == 1 do
              throwError "Expected exactly one original input {m}"
          let ea := e.getAppArgs
          unless e.getAppFn'.isConstOf `Exists && ea.size == 2 do
            throwError "Expected constructed existential sign map"
          let homType := ea[0]!
          let ha := homType.getAppArgs
          unless homType.getAppFn'.isConstOf `MonoidHom && ha.size == 4 do
            throwError "Existential witness must be an actual monoid hom"
          let quotient := ha[1]!
          let qa := quotient.getAppArgs
          unless quotient.getAppFn'.isConstOf `HasQuotient.Quotient && qa.size == 4 do
            throwError "Expected literal quotient type in constructed pc target"
          let component := qa.back!
          sameComponent component (← getInput inputs `A) (← getInput inputs `targetGeometry)
          let points := qa[0]!
          let pointArgs := points.getAppArgs
          unless points.getAppFn'.isConstOf `Subtype && pointArgs.size == 2 do
            throwError "Expected literal SetLike subtype for projective centralizer points"
          let subgroup ← match pointArgs[1]! with
            | .lam _ _ membership _ => do
              let ma := membership.getAppArgs
              unless membership.getAppFn'.isConstOf `Membership.mem && ma.size == 5 &&
                  ma[2]!.getAppFn'.isConstOf `SetLike.instMembership && ma[4]! == .bvar 0 do
                throwError "Wrong SetLike carrier predicate"
              pure ma[3]!
            | _ => throwError "Expected explicit actual projective-centralizer carrier predicate"
          unless subgroup.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ProjectiveCentralizer do
            throwError "Wrong projective centralizer subgroup"
          for m in #[`J, `X, `uSO] do
            unless subgroup.getAppArgs.contains (← getInput inputs m) do
              throwError "Projective centralizer changed original {m}"
          match ea[1]! with
          | .lam n ty body bi =>
            withLocalDecl n bi ty fun pc => do
              let pred := body.instantiate1 pc
              let pa := pred.getAppArgs
              unless pred.getAppFn'.isConstOf `And && pa.size == 2 do
                throwError "Expected onto, kernel and representative conclusions"
              let onto := pa[0]!
              unless onto.getAppFn'.isConstOf `Function.Surjective do
                throwError "Missing constructed-map surjectivity"
              let function := onto.getAppArgs.back!
              unless function.getAppFn'.isConstOf `DFunLike.coe && function.getAppArgs.back! == pc do
                throwError "Onto conclusion is not for the SAME constructed pc"
              let remaining := pa[1]!
              let ra := remaining.getAppArgs
              unless remaining.getAppFn'.isConstOf `And && ra.size == 2 do
                throwError "Missing kernel and representative pair"
              match ra[0]! with
              | .forallE _ _ kb _ =>
                unless kb.getAppFn'.isConstOf `Iff do throwError "Missing kernel iff"
              | _ => throwError "Kernel must quantify all even-sign vectors"
              match ra[1]! with
              | .forallE nx tx bx bix =>
                withLocalDecl nx bix tx fun x => do
                  let eq := bx.instantiate1 x
                  let eqargs := eq.getAppArgs
                  unless eq.getAppFn'.isConstOf `Eq && eqargs.size == 3 do
                    throwError "Representative conclusion is not an equality"
                  let (leftMap, deltaX) ← homApplication eqargs[1]!
                  unless leftMap == pc do throwError "Representative equation uses another pc"
                  let (delta, deltaArg) ← homApplication deltaX
                  unless deltaArg == x && delta.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns do
                    throwError "Representative left side is not SAME naturalSigns x"
                  for m in #[`lengths, `J, `X, `B, `reduce, `embed, `L, `bits, `D, `h2, `hodd] do
                    unless delta.getAppArgs.contains (← getInput inputs m) do
                      throwError "Natural signs changed original argument {m}"
                  let (mk, qx) ← homApplication eqargs[2]!
                  let mkArgs := mk.getAppArgs
                  unless mk.getAppFn'.isConstOf `QuotientGroup.mk' && mkArgs.size == 4 && mkArgs[2]! == component do
                    throwError "Representative target is not quotient by SAME actual component"
                  checkNormal inputs mkArgs[3]!
                  let (q, qarg) ← homApplication qx
                  unless qarg == x && q.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap do
                    throwError "Representative right side is not SAME constructed quotient restriction"
                  for m in #[`J, `X, `h2, `uSO, `hu, `hX] do
                    unless q.getAppArgs.contains (← getInput inputs m) do
                      throwError "Projective map changed original argument {m}"
                  logInfo m!"FEIT_COMPONENT_QUOTIENT_REPRESENTATIVE_PASS {target}: {eq}"
              | _ => throwError "Representative equation must quantify actual naturalSO points"
          | _ => throwError "Expected explicit existential predicate lambda"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={inputs.size}; required={required.size}; outerLets={lets}"
    visit 128 info.type #[] 0

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedProjectiveComponentR67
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
            if #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.PublishedComponentImageLaw, `Feit.OddDOriginalRepeatedProjectiveComponentR67.OriginalProjectiveGeometry].contains n then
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
    let main := `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation
    let info ← getConstInfo main
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual main body"
    let types ← constants s!"{main}:TYPE" info.type
    let values ← constants s!"{main}:VALUE" value
    let requiredType : Array Name := #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.PublishedComponentImageLaw,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.OriginalProjectiveGeometry,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ProjectiveCentralizer,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap]
    let requiredValue : Array Name := #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_signs_surjective,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_scalar_sign,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv_apply,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_surjective,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_kernel,
      `Feit.OddDOriginalRepeatedComponentModelR67.signProjection_apply_delta]
    for n in requiredType do
      unless types.contains n do throwError "Missing precise original component input {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing constructed sign presentation provider {n}"
    if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
      throwError "Unexpected supplied original component presentation"
    logInfo m!"FEIT_COMPONENT_MAIN_PROVIDER_PASS {main}: type={requiredType}; value={requiredValue}"
    for (target, required) in #[(`Feit.OddDOriginalRepeatedProjectiveComponentR67.naturalToSpecial_surjective, #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_SO_eq_sign_special]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_signs_surjective, #[`Feit.OddDOriginalRepeatedComponentModelR67.specialSigns_surjective,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.reduction_surjective,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.naturalToSpecial_surjective]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.original_natural_scalar_sign, #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.negativeIdentity_sign_vector]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv, #[`QuotientGroup.quotientMulEquivOfEq,
      `QuotientGroup.quotientKerEquivOfSurjective,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap_kernel,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image, #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.PublishedComponentImageLaw.component_image,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.OriginalProjectiveGeometry.restriction_regular,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.original_natural_sign_kernel,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal, #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image,
      `Subgroup.Normal.map,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.original_projective_centralizer_surjective]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.original_scalar_component_image, #[`Subgroup.map_map,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv_apply,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_eq_image]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv, #[`QuotientGroup.congr,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_scalar_component_image]),
      (`Feit.OddDOriginalRepeatedProjectiveComponentR67.originalProjectiveComponentEquiv_apply, #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.originalScalarQuotientEquiv_apply])] do
      let provider ← getConstInfo target
      let some body := provider.value? (allowOpaque := true) | throwError "Missing provider {target}"
      let found ← constants s!"{target}:VALUE" body target
      for n in required do
        unless found.contains n do throwError "Missing exact component provider {n} in {target}"
      logInfo m!"FEIT_COMPONENT_FRAGMENT_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedProjectiveComponentR67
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
