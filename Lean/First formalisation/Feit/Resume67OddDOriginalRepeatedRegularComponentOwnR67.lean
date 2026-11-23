import Feit.AxiomGate
import Feit.OddDOriginalRepeatedRegularComponentR67

/-! Strict original regular-component audit. The actual connected torus kernel,
UC2 preimage, derived Normal, literal component quotient and inverse cached
sign transport are inspected. Original model/source-law inhabitants remain
explicit. All named argument order and evenSigns/centralSign atoms require
source and actual-output review; raw occurrence/containment is not positional
identity. Every target-module declaration and stored value is checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_kernel_connected,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal,
      `Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_sign_presentation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalRepeatedRegularComponentR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_kernel_connected
feit_report_type Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_kernel_connected
#print Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_kernel_connected
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage
feit_report_type Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage
#print Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal
feit_report_type Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal
#print Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply
feit_report_type Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply
#print Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_sign_presentation
feit_report_type Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_sign_presentation
#print Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_sign_presentation
#print Feit.OddDOriginalRepeatedRegularComponentR67.RegularComponentLanguage
#print Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws
#print Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry
#print Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_kernel_connected,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal,
      `Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_sign_presentation] do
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
    let target := `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_sign_presentation
    let info ← getConstInfo target
    let required : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `Spin, `spinGeometry,
      `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `coverLaw, `S,
      `alpha, `beta, `hfaith, `eAdj, `hAdj, `R, `unitGeometry, `torusGeometry,
      `spinTorusGeometry, `regularAmbientGeometry, `regularCentralizerGeometry,
      `targetGeometry, `connectedLaws, `componentLaws, `C, `ambientGeometry,
      `factorGeometry, `productGeometry, `soGeometry, `G, `imageLaw, `T]
    let normalRequired := required.filter (· != `hfaith)
    let forbidden : Array Name := #[`pc, `hcard, `htotal, `hfixed, `hkernel,
      `hcentralizer_onto, `hregular_onto, `hequiv, `hConnectedKernel, `hMatched,
      `hC0, `hcomponent, `hNormal, `componentPresentation]
    let getInput (inputs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      for (m,x) in inputs do
        if m == n then return x
      throwError "Missing stored original input {n}"
    let homApplication (e : Expr) : MetaM (Expr × Expr) := do
      let args := e.getAppArgs
      unless e.getAppFn'.isConstOf `DFunLike.coe && args.size >= 2 do
        throwError "Expected literal bundled hom application, got {e}"
      return (args[args.size - 2]!, args[args.size - 1]!)
    let sameComponent (e A geometry : Expr) : MetaM Unit := do
      let args := e.getAppArgs
      unless args.size > 0 && args.back! == geometry do
        throwError "Wrong actual identity-component geometry {e}"
      let fn := e.getAppFn'
      if fn.isConstOf `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.component then
        unless args.contains A do throwError "Wrong algebraic interpretation language"
      else
        match fn with
        | .proj n i body =>
          unless n == `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage && body == A do
            throwError "Wrong component projection body"
          let some si := Lean.getStructureInfo? (← getEnv) n | throwError "Missing component metadata"
          unless si.getProjFn? i == some `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.component do
            throwError "Wrong algebraic language projection"
        | _ => throwError "Expected actual algebraic component projection"
    let checkNormal (inputs : Array (Name × Expr)) (value : Expr) : MetaM Unit := do
      unless value.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal do
        throwError "Source Normal instance is not the derived original theorem"
      let ty ← inferType value
      unless ty.getAppFn'.isConstOf `Subgroup.Normal do throwError "Wrong Normal type"
      sameComponent ty.getAppArgs.back! (← getInput inputs `A)
        (← getInput inputs `regularCentralizerGeometry)
      let args := value.getAppArgs
      unless args.size == 51 do throwError "Derived source Normal application has wrong argument count"
      for n in normalRequired do
        let expected ← getInput inputs n
        unless (args.filter (· == expected)).size == 1 do
          throwError "Derived source Normal changed original input {n}"
      logInfo m!"FEIT_STORED_DERIVED_NORMAL_VALUE {target}: {ty} := {value}"
    let checkRegularCarrier (inputs : Array (Name × Expr)) (points : Expr) : MetaM Unit := do
      let pa := points.getAppArgs
      unless points.getAppFn'.isConstOf `Subtype && pa.size == 2 do
        throwError "Expected literal regular-centralizer subtype"
      let subgroup ← match pa[1]! with
        | .lam _ _ membership _ => do
          let ma := membership.getAppArgs
          unless membership.getAppFn'.isConstOf `Membership.mem && ma.size == 5 &&
              ma[2]!.getAppFn'.isConstOf `SetLike.instMembership && ma[4]! == .bvar 0 do
            throwError "Wrong regular-centralizer carrier predicate"
          pure ma[3]!
        | _ => throwError "Expected explicit SetLike carrier predicate"
      unless subgroup.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularCentralizer &&
          subgroup.getAppArgs.size == 7 do
        throwError "Wrong original regular centralizer subgroup"
      for n in #[`K, `Spin, `alpha, `beta, `uSpin] do
        unless subgroup.getAppArgs.contains (← getInput inputs n) do
          throwError "Regular centralizer changed original input {n}"
    let checkRegularMap (inputs : Array (Name × Expr)) (q : Expr) : MetaM Unit := do
      unless q.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap &&
          q.getAppArgs.size == 31 do throwError "Wrong original regular-centralizer map"
      for n in #[`K, `Spin, `s, `t, `lengths, `J, `X, `B, `reduce, `embed, `L, `bits,
          `D, `h2, `hodd, `uSO, `A, `P, `spinGeometry, `ambientSOGeometry,
          `adjointGeometry, `piSO, `uSpin, `S, `alpha, `beta, `eAdj, `hAdj] do
        let expected ← getInput inputs n
        unless (q.getAppArgs.filter (· == expected)).size == 1 do
          throwError "Regular map changed original input {n}"
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array (Name × Expr)) (lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Regular-component telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied original outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            visit fuel (body.instantiate1 x) (inputs.push (n,x)) lets
        | .mdata _ body => visit fuel body inputs lets
        | .letE _ _ value body _ =>
          if lets >= 1 then throwError "Unexpected additional outer proof let"
          checkNormal inputs value
          visit fuel (body.instantiate1 value) inputs (lets + 1)
        | _ =>
          unless inputs.size == 52 do throwError "Expected52 original inputs, got{inputs.size}"
          for n in required do
            unless (inputs.filter (fun p => p.1 == n)).size == 1 do
              throwError "Expected exactly one original input {n}"
          let ea := e.getAppArgs
          unless e.getAppFn'.isConstOf `Exists && ea.size == 2 do
            throwError "Expected constructed original regular sign map"
          let homType := ea[0]!
          let ha := homType.getAppArgs
          unless homType.getAppFn'.isConstOf `MonoidHom && ha.size == 4 do
            throwError "Constructed witness must be a monoid hom"
          let quotient := ha[1]!
          let qa := quotient.getAppArgs
          unless quotient.getAppFn'.isConstOf `HasQuotient.Quotient && qa.size == 4 do
            throwError "Expected literal actual component quotient"
          let component := qa.back!
          sameComponent component (← getInput inputs `A) (← getInput inputs `regularCentralizerGeometry)
          checkRegularCarrier inputs qa[0]!
          match ea[1]! with
          | .lam n ty body bi =>
            withLocalDecl n bi ty fun pc => do
              let pred := body.instantiate1 pc
              let pa := pred.getAppArgs
              unless pred.getAppFn'.isConstOf `And && pa.size == 2 do throwError "Missing onto/kernel/representative"
              let onto := pa[0]!
              unless onto.getAppFn'.isConstOf `Function.Surjective do throwError "Missing onto conclusion"
              let function := onto.getAppArgs.back!
              unless function.getAppFn'.isConstOf `DFunLike.coe && function.getAppArgs.back! == pc do
                throwError "Onto is not for the SAME constructed pc"
              let rest := pa[1]!
              let ra := rest.getAppArgs
              unless rest.getAppFn'.isConstOf `And && ra.size == 2 do throwError "Missing kernel/representative pair"
              match ra[0]! with
              | .forallE _ _ kb _ =>
                unless kb.getAppFn'.isConstOf `Iff do throwError "Missing kernel iff"
              | _ => throwError "Kernel must quantify all even-sign vectors"
              match ra[1]! with
              | .forallE nx tx bx bix =>
                withLocalDecl nx bix tx fun x => do
                  match bx.instantiate1 x with
                  | .forallE nr tr br bir =>
                    checkRegularCarrier inputs tr
                    withLocalDecl nr bir tr fun r => do
                      match br.instantiate1 r with
                      | .forallE nh th bh bih =>
                        let he := th.getAppArgs
                        unless th.getAppFn'.isConstOf `Eq && he.size == 3 do
                          throwError "Representative compatibility must be SAME image equality"
                        let (qreg, regArg) ← homApplication he[1]!
                        unless regArg == r do throwError "Regular image changes point"
                        checkRegularMap inputs qreg
                        let (qso, soArg) ← homApplication he[2]!
                        unless soArg == x && qso.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap do
                          throwError "Natural image is not SAME projective centralizer map"
                        for n in #[`J, `X, `h2, `uSO, `hu, `hX] do
                          unless qso.getAppArgs.contains (← getInput inputs n) do
                            throwError "Projective map changes original input {n}"
                        withLocalDecl nh bih th fun h => do
                          let eq := bh.instantiate1 h
                          let eqargs := eq.getAppArgs
                          unless eq.getAppFn'.isConstOf `Eq && eqargs.size == 3 do throwError "Missing representative equality"
                          let (leftMap, deltaX) ← homApplication eqargs[1]!
                          unless leftMap == pc do throwError "Representative uses another pc"
                          let (delta, deltaArg) ← homApplication deltaX
                          unless deltaArg == x && delta.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedIdentityComponentR67.naturalSigns do
                            throwError "Representative left side is not SAME naturalSigns x"
                          for n in #[`lengths, `J, `X, `B, `reduce, `embed, `L, `bits, `D, `h2, `hodd] do
                            unless delta.getAppArgs.contains (← getInput inputs n) do
                              throwError "Natural signs change original input {n}"
                          let (mk, mkArg) ← homApplication eqargs[2]!
                          let ma := mk.getAppArgs
                          unless mkArg == r && mk.getAppFn'.isConstOf `QuotientGroup.mk' &&
                              ma.size == 4 && ma[2]! == component do
                            throwError "Representative target changes component or point"
                          checkNormal inputs ma[3]!
                          logInfo m!"FEIT_REGULAR_COMPONENT_REPRESENTATIVE_PASS {target}: {th} → {eq}"
                      | _ => throwError "Missing same-image implication in conclusion"
                  | _ => throwError "Missing regular-centralizer representative binder"
              | _ => throwError "Missing naturalSO representative binder"
          | _ => throwError "Expected explicit existential predicate"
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
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedRegularComponentR67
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
            if #[`Feit.OddDOriginalRepeatedRegularComponentR67.RegularComponentLanguage, `Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws, `Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry, `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws].contains n then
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
    let main := `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_sign_presentation
    let info ← getConstInfo main
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual original main body"
    let types ← constants s!"{main}:TYPE" info.type
    let values ← constants s!"{main}:VALUE" value
    let requiredType : Array Name := #[`Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry,
      `Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws, `Feit.OddDOriginalRepeatedRegularComponentR67.RegularComponentLanguage,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.OriginalProjectiveGeometry,
      `Feit.OddDOriginalRepeatedIdentityComponentR67.OriginalGeometricInput,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularCentralizer,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.centralSign]
    let requiredValue : Array Name := #[`Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv,
      `Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply,
      `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_sign_presentation]
    for n in requiredType do
      unless types.contains n do throwError "Missing exact original input/type provider {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing cached original sign provider {n}"
    if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
      throwError "Unexpected supplied original component presentation"
    logInfo m!"FEIT_REGULAR_COMPONENT_MAIN_PROVIDER_PASS {main}: type={requiredType}; value={requiredValue}"
    for (target, required) in #[
      (`Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_kernel_connected,
        #[`Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws.gm_connected,
          `Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws.product_connected,
          `Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws.image_connected,
          `Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry.gm_model,
          `Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry.torus_product_model,
          `Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry.torus_regular,
          `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel]),
      (`Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage,
        #[`Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws.connected_kernel_preimage,
          `Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry.projection_regular,
          `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_kernel_connected,
          `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective]),
      (`Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal,
        #[`Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage,
          `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal,
          `Subgroup.Normal.comap]),
      (`Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv,
        #[`Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal,
          `Feit.OddDOriginalRepeatedProjectiveComponentR67.original_projective_component_normal,
          `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_preimage,
          `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective,
          `QuotientGroup.quotientMulEquivOfEq,
          `QuotientGroup.quotientKerEquivOfSurjective,
          `QuotientGroup.eq_one_iff, `QuotientGroup.mk'_surjective]),
      (`Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply,
        #[`Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv, `QuotientGroup.mk'])] do
      let provider ← getConstInfo target
      let some body := provider.value? (allowOpaque := true) | throwError "Missing provider {target}"
      -- Reflexivity need not retain the unreduced equivalence in its VALUE.
      -- Its exact TYPE supplies the representative contract; VALUE remains mandatory.
      let scanType := target == `Feit.OddDOriginalRepeatedRegularComponentR67.originalRegularComponentEquiv_apply
      let label := if scanType then "TYPE" else "VALUE"
      let root := if scanType then provider.type else body
      let helperPrefix := if scanType then Name.anonymous else target
      let found ← constants s!"{target}:{label}" root helperPrefix
      for n in required do
        unless found.contains n do throwError "Missing exact component provider {n} in {target}"
      logInfo m!"FEIT_REGULAR_COMPONENT_FRAGMENT_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedRegularComponentR67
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
