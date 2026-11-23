import Feit.AxiomGate
import Feit.OddDOriginalRepeatedRationalClassesR67

/-! Strict ordinary-kernel audit of all actual rational geometric conjugates.
The original caller must obtain the base input from the exact accepted parent;
its orbit, class component, induced Frobenius and derived Normal remain literal.
Named-position guards are explicit; arbitrary typeclass/proof arguments and
unexpanded stored proof displays retain source/actual-output review obligations. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedRationalClassesR67.chosenConjugator_spec,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalCentralizerTransport_apply,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalTwist_val,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_centralizer_frobenius_square,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_image,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentTransport_mk,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_stable,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius_mk,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_quotient_square,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_all_class_inputs,
      `Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedRationalClassesR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.chosenConjugator_spec
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.chosenConjugator_spec
#print Feit.OddDOriginalRepeatedRationalClassesR67.chosenConjugator_spec
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rationalCentralizerTransport_apply
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rationalCentralizerTransport_apply
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalCentralizerTransport_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rationalTwist_val
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rationalTwist_val
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalTwist_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rational_centralizer_frobenius_square
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rational_centralizer_frobenius_square
#print Feit.OddDOriginalRepeatedRationalClassesR67.rational_centralizer_frobenius_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_image
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_image
#print Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_image
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal
#print Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentTransport_mk
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentTransport_mk
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentTransport_mk
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_stable
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_stable
#print Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_stable
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius_mk
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius_mk
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius_mk
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_quotient_square
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_quotient_square
#print Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_quotient_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.rational_all_class_inputs
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.rational_all_class_inputs
#print Feit.OddDOriginalRepeatedRationalClassesR67.rational_all_class_inputs
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs
feit_report_type Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs
#print Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs
#print Feit.OddDOriginalRepeatedRationalClassesR67.Centralizer
#print Feit.OddDOriginalRepeatedRationalClassesR67.RationalConjugate
#print Feit.OddDOriginalRepeatedRationalClassesR67.chosenConjugator
#print Feit.OddDOriginalRepeatedRationalClassesR67.centralizerConjugation
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalCentralizerTransport
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalTwist
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentTransport
#print Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedRationalClassesR67.chosenConjugator_spec,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalCentralizerTransport_apply,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalTwist_val,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_centralizer_frobenius_square,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_image,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentTransport_mk,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_stable,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius_mk,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_quotient_square,
      `Feit.OddDOriginalRepeatedRationalClassesR67.rational_all_class_inputs,
      `Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs] do
      let info ← getConstInfo declaration
      forallTelescopeReducing info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs
    let info ← getConstInfo target
    let required : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `Spin, `spinGeometry,
      `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `coverLaw, `S,
      `alpha, `beta, `hfaith, `eAdj, `hAdj, `R, `unitGeometry, `torusGeometry,
      `spinTorusGeometry, `regularAmbientGeometry, `regularCentralizerGeometry,
      `targetGeometry, `connectedLaws, `componentLaws, `C, `ambientGeometry,
      `factorGeometry, `productGeometry, `soGeometry, `G, `imageLaw, `T, `sigma, `FC, `U, `radicalLaws, `M, `FS, `hFS, `huSpin, `hpi, `FT, `hterminal, `classGeometry, `hClassModel, `hConjugation, `c]

    let parentRequired := required.filter (fun n => !#[`classGeometry, `hClassModel, `hConjugation, `c].contains n)
    let forbidden : Array Name := #[`pc, `hc, `hbase, `hall, `hstable, `hcard, `htotal,
      `hfixed, `hkernel, `FSO, `hfield, `transport, `twist, `hNormal, `hcomponent,
      `hcentralizer_onto, `hregular_onto, `hC0, `hequiv, `hSO, `hReg]
    let getInput (inputs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      for (m,x) in inputs do
        if m == n then return x
      throwError "Missing stored original input {n}"
    let exactPartialNamed (inputs : Array (Name × Expr)) (e : Expr)
        (head : Name) (remaining : Nat) (names : Array Name) : MetaM Unit := do
      unless e.getAppFn'.isConstOf head do throwError "Wrong constructed provider head {head}: {e}"
      let args := e.getAppArgs
      let ci ← getConstInfo head
      forallTelescope ci.type fun xs _ => do
        unless args.size + remaining == xs.size do throwError "Wrong provider partial arity {head}"
        let mut seen : Array Name := #[]
        for i in [:args.size] do
          let d ← xs[i]!.fvarId!.getDecl
          if names.contains d.userName then
            unless args[i]! == (← getInput inputs d.userName) do
              throwError "Provider changed original position {head}.{d.userName}"
            seen := seen.push d.userName
        for n in names do
          unless (seen.filter (· == n)).size == 1 do throwError "Missing exact provider position {head}.{n}"
      logInfo m!"FEIT_CONSTRUCTED_ORIGINAL_PROVIDER {head}: {e}"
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

    let exactPairs (e : Expr) (head : Name) (pairs : Array (Name × Expr)) : MetaM Unit := do
      unless e.getAppFn'.isConstOf head do throwError "Wrong same-map provider head {head}: {e}"
      let args := e.getAppArgs
      let ci ← getConstInfo head
      forallTelescope ci.type fun xs _ => do
        unless args.size == xs.size do throwError "Wrong full same-map provider arity {head}"
        for (n,expected) in pairs do
          let mut count : Nat := 0
          for i in [:xs.size] do
            let d ← xs[i]!.fvarId!.getDecl
            if d.userName == n then
              unless args[i]! == expected do throwError "Changed same-map named position {head}.{n}"
              count := count+1
          unless count == 1 do throwError "Missing unique same-map declared position {head}.{n}"
      logInfo m!"FEIT_RATIONAL_EXACT_PROVIDER {head}: {e}"
    let namedArg (e : Expr) (n : Name) : MetaM Expr := do
      let some head := e.getAppFn'.constName? | throwError "Expected constant application"
      let ci ← getConstInfo head
      forallTelescope ci.type fun xs _ => do
        let args := e.getAppArgs
        unless args.size == xs.size do throwError "Expected full provider application {head}"
        for i in [:xs.size] do
          let d ← xs[i]!.fvarId!.getDecl
          if d.userName == n then return args[i]!
        throwError "Missing provider argument {head}.{n}"
    let checkBaseNormal (inputs : Array (Name × Expr)) (normal : Expr) : MetaM Unit := do
      exactPartialNamed inputs normal
        `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal 0
        (parentRequired.filter (fun n => !#[`hfaith, `sigma, `FC, `U, `radicalLaws, `M, `FS, `hFS, `huSpin, `hpi, `FT, `hterminal].contains n))
      let nt ← inferType normal
      unless nt.getAppFn'.isConstOf `Subgroup.Normal do throwError "Wrong base Normal result"
      sameComponent nt.getAppArgs.back! (← getInput inputs `A) (← getInput inputs `regularCentralizerGeometry)
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array (Name × Expr)) (lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Original rational-class telescope exceeded128 nodes"
      | fuel+1 =>
        match e with
        | .forallE n t b bi =>
          if forbidden.contains n then throwError "Supplied original outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            visit fuel (b.instantiate1 x) (inputs.push (n,x)) lets
        | .mdata _ b => visit fuel b inputs lets
        | .letE _ t value b _ =>
          unless t.getAppFn'.isConstOf `Subgroup.Normal do throwError "Unexpected non-Normal original type let"
          unless value.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal ||
              value.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal do
            throwError "Unexpected supplied original Normal proof"
          logInfo m!"FEIT_RATIONAL_TYPE_NORMAL_LET: {t} := {value}"
          visit fuel (b.instantiate1 value) inputs (lets+1)
        | _ =>
          unless inputs.size == 67 do throwError "Expected67 original and class inputs, got{inputs.size}"
          for n in required do
            unless (inputs.filter (fun p => p.1 == n)).size == 1 do throwError "Expected one original input {n}"
          let c ← getInput inputs `c
          let orbit ← inferType c
          let oa := orbit.getAppArgs
          unless orbit.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRationalClassesR67.RationalConjugate && oa.size == 4 do
            throwError "Class is not a literal F-fixed geometric-conjugacy point"
          let actualF := oa[2]!
          let actualU := oa[3]!
          exactPartialNamed inputs actualF `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius 0
            #[`K, `Spin, `alpha, `beta, `FS, `hFS, `FT, `hterminal]
          let ua := actualU.getAppArgs
          unless actualU.getAppFn'.isConstOf `DFunLike.coe && ua.size >= 2 do
            throwError "Original point is not a literal hom application"
          let spinMap := ua[ua.size-2]!
          unless spinMap.getAppFn'.isConstOf `Feit.OddDOriginalBoundaryCoordinatesR57.spin do
            throwError "Original point is not the literal regular image of uSpin"
          unless ua.back! == (← getInput inputs `uSpin) do throwError "Changed original uSpin"
          let terminal ← namedArg spinMap `j
          exactPartialNamed inputs terminal `Feit.OddDOriginalRepeatedRegularCentralizerR67.terminalCentreMap 0
            #[`K, `Spin, `alpha, `beta]
          exactPairs spinMap `Feit.OddDOriginalBoundaryCoordinatesR57.spin
            #[(`H,(← getInput inputs `Spin)),(`j,terminal)]
          logInfo m!"FEIT_RATIONAL_ACTUAL_ORBIT: {orbit}"
          let ea := e.getAppArgs
          unless e.getAppFn'.isConstOf `Exists && ea.size == 2 do throwError "Expected derived class pc"
          let homType := ea[0]!
          let ha := homType.getAppArgs
          unless homType.getAppFn'.isConstOf `MonoidHom && ha.size == 4 do throwError "Class pc is not a literal hom"
          let domain := ha[0]!
          unless domain.getAppFn'.isConstOf `Multiplicative && domain.getAppArgs.size == 1 do throwError "Class pc lost multiplicative even-sign domain"
          let carrier := domain.getAppArgs[0]!
          unless carrier.getAppFn'.isConstOf `Subtype && carrier.getAppArgs.size == 2 do
            throwError "Even-sign domain is not its literal SetLike subtype carrier"
          let even ← match carrier.getAppArgs[1]! with
            | .lam _ _ membership _ => do
              let ma := membership.getAppArgs
              unless membership.getAppFn'.isConstOf `Membership.mem && ma.size == 5 &&
                  ma[2]!.getAppFn'.isConstOf `SetLike.instMembership && ma[4]! == .bvar 0 do
                throwError "Wrong even-sign SetLike carrier predicate"
              pure ma[3]!
            | _ => throwError "Expected explicit even-sign carrier predicate"
          unless even.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns && even.getAppArgs == #[(← getInput inputs `s),(← getInput inputs `t)] do
            throwError "Class pc changed exact even-sign subgroup or ordered s/t"
          logInfo m!"FEIT_RATIONAL_EXACT_SIGN_CARRIER: {carrier}"
          let quotient := ha[1]!
          let qa := quotient.getAppArgs
          unless quotient.getAppFn'.isConstOf `HasQuotient.Quotient && qa.size == 4 do throwError "Class pc codomain is not literal component quotient"
          let A ← getInput inputs `A
          let cg ← getInput inputs `classGeometry
          sameComponent qa.back! A (mkApp cg c)
          match ea[1]! with
          | .lam n ty b bi =>
            withLocalDecl n bi ty fun pc => do
              let result := b.instantiate1 pc
              let ra := result.getAppArgs
              unless result.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput && ra.size == 6 && ra[4]! == pc && ra[2]! == quotient do
                throwError "Class conclusion is not complete same-pc OriginalComponentInput"
              let F := ra[5]!
              let pairs := #[( `A,A),(`F,actualF),(`a,actualU),
                (`baseGeometry,(← getInput inputs `regularCentralizerGeometry)),
                (`classGeometry,cg),(`imageLaw,(← getInput inputs `imageLaw)),
                (`hConjugation,(← getInput inputs `hConjugation)),(`c,c)]
              exactPairs F `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius pairs
              let n0 ← namedArg F `n0
              checkBaseNormal inputs n0
              let stable ← namedArg F `hstable
              unless stable.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedFrobeniusR67.original_regular_component_frobenius_stable do
                throwError "Base stability was not derived on exact original component"
              let ha ← namedArg F `ha
              let hat ← inferType ha
              unless hat.getAppFn'.isConstOf `Eq && hat.getAppArgs.size == 3 do throwError "Original rationality proof has wrong equality type"
              unless hat.getAppArgs[2]! == actualU do throwError "Original rationality proof changes point"
              logInfo m!"FEIT_RATIONAL_STORED_FROBENIUS: {F}"
              logInfo m!"FEIT_RATIONAL_STORED_STABILITY: {stable}"
              logInfo m!"FEIT_RATIONAL_STORED_BASE_FIXED: {hat} := {ha}"
              logInfo m!"FEIT_RATIONAL_COMPONENT_INPUT_PASS: {result}"
          | _ => throwError "Expected explicit class pc predicate"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={inputs.size}; required={required.size}; outerLets={lets}"
    visit 128 info.type #[] 0
    let some value := info.value? (allowOpaque := true) | throwError "Missing original caller value"
    lambdaTelescope value fun xs body => do
      let mut inputs : Array (Name × Expr) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        inputs := inputs.push (d.userName,x)
      let parent := `Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input
      let mut pending := [body]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut fuel := 65536
      let mut count : Nat := 0
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Parent application scan exceeded65536 nodes"
          fuel := fuel-1
          seen := seen.insert key
          if e.getAppFn'.isConstOf parent && e.getAppArgs.size == 63 then
            exactPartialNamed inputs e parent 0 parentRequired
            count := count+1
          else
            match e with
            | .app f a => pending := f :: a :: pending
            | .lam _ t b _ | .forallE _ t b _ => pending := t :: b :: pending
            | .letE _ t v b _ => pending := t :: v :: b :: pending
            | .mdata _ b | .proj _ _ b => pending := b :: pending
            | _ => pure ()
      unless count > 0 do throwError "Original caller never invokes exact accepted base input"
      logInfo m!"FEIT_RATIONAL_PARENT_APPLICATION_PASS: parent={parent}; count={count}; outerLambdas={xs.size}; namedPositions={parentRequired.size}"

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedRationalClassesR67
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
            if #[`Subgroup.Normal, `Feit.OddDOriginalRepeatedProjectiveComponentR67.PublishedComponentImageLaw, `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage, `Feit.OddDOriginalRepeatedRegularComponentR67.RegularComponentLanguage, `Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws, `Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry, `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws].contains n then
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
    for (name,providers,kind) in #[
      (`Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs,
        #[`Feit.OddDOriginalRepeatedRationalClassesR67.RationalConjugate,
          `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius,
          `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal,
          `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal,
          `Feit.OddDOriginalRepeatedFrobeniusR67.original_regular_component_frobenius_stable,
          `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius,
          `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput,
          `Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns], false),
      (`Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs,
        #[`Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input,
          `Feit.OddDOriginalRepeatedRationalClassesR67.rational_all_class_inputs,
          `Feit.OddDOriginalRepeatedFrobeniusR67.original_regular_component_frobenius_stable,
          `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentTransport], true),
      (`Feit.OddDOriginalRepeatedRationalClassesR67.rational_all_class_inputs,
        #[`Feit.OddDOriginalRepeatedComponentModelR67.all_class_twisted_inputs], true),
      (`Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_image,
        #[`Feit.OddDOriginalRepeatedProjectiveComponentR67.PublishedComponentImageLaw.component_image], true),
      (`Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal,
        #[`Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_image, `Subgroup.Normal.map], true),
      (`Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_stable,
        #[`Feit.OddDOriginalRepeatedRationalClassesR67.rational_centralizer_frobenius_square, `Subgroup.Normal.conj_mem], true),
      (`Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_quotient_square,
        #[`Feit.OddDOriginalRepeatedRationalClassesR67.rational_centralizer_frobenius_square], true)
    ] do
      let ci ← getConstInfo name
      let root ← if kind then
        match ci.value? (allowOpaque := true) with
        | some value => pure value
        | none => throwError "Missing raw provider value {name}"
        else pure ci.type
      let label := s!"{name}:{if kind then "VALUE" else "TYPE"}"
      let found ← constants label root (if kind then name else .anonymous)
      for n in providers do
        unless found.contains n do throwError "Missing exact raw provider {label}: {n}"
      logInfo m!"FEIT_RATIONAL_PROVIDER_PASS {label}: {providers}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedRationalClassesR67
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
