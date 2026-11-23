import Feit.AxiomGate
import Feit.OddDOriginalRepeatedFiniteTaylorR67

/-! Strict ordinary-kernel audit of the actual finite Taylor application.
Literal fixed subgroup/class fibre, SAME rho, original all-class arguments and
constructed component data are checked. Raw occurrences and named positions
supplement complete source and actual-output review; no imported proof replay.
The bound class point, implicit instance/proof slots and weighted Taylor atoms
retain explicit full source/TYPE review, not an invented all-atom parser. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedFiniteTaylorR67.representative_in_geometric_class,
      `Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative_val,
      `Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass_val,
      `Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedFiniteTaylorR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedFiniteTaylorR67.representative_in_geometric_class
feit_report_type Feit.OddDOriginalRepeatedFiniteTaylorR67.representative_in_geometric_class
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.representative_in_geometric_class
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative_val
feit_report_type Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative_val
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass_val
feit_report_type Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass_val
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total
feit_report_type Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.fixedGroup
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.rationalClassFibre
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative
#print Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedFiniteTaylorR67.representative_in_geometric_class,
      `Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative_val,
      `Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass_val,
      `Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total] do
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
    let target := `Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total
    let info ← getConstInfo target
    let originalNames : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `Spin, `spinGeometry,
      `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `coverLaw, `S,
      `alpha, `beta, `hfaith, `eAdj, `hAdj, `R, `unitGeometry, `torusGeometry,
      `spinTorusGeometry, `regularAmbientGeometry, `regularCentralizerGeometry,
      `targetGeometry, `connectedLaws, `componentLaws, `C, `ambientGeometry,
      `factorGeometry, `productGeometry, `soGeometry, `G, `imageLaw, `T, `sigma,
      `FC, `U, `radicalLaws, `M, `FS, `hFS, `huSpin, `hpi, `FT, `hterminal,
      `classGeometry, `hClassModel, `hConjugation]
    let required := originalNames ++ #[`r, `hr, `rho, `Drho, `Gamma, `Y,
      `hTaylor, `hY, `Uc, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `hst,
      `Dcusp, `DA, `OG, `OH, `Ocusp, `g, `h, `c, `num, `den, `a,
      `hCusp, `hHook, `hg, `hh, `hOG, `hOH, `hJordan]
    let forbidden : Array Name := #[`pc, `hc, `Ac, `Fc, `c0, `hbase, `hall,
      `htotal, `hcard, `hfixed, `hkernel, `FSO, `hfield, `hSO, `hReg,
      `hNormal, `hcomponent, `hregular_onto, `transport, `twist]
    let getInput (inputs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      for (m,x) in inputs do
        if m == n then return x
      throwError "Missing exact finite-Taylor input {n}"
    let exactNamed (inputs : Array (Name × Expr)) (e : Expr)
        (head : Name) (names : Array Name) : MetaM Unit := do
      unless e.getAppFn'.isConstOf head do throwError "Wrong provider head {head}: {e}"
      let args := e.getAppArgs
      let ci ← getConstInfo head
      forallTelescope ci.type fun xs _ => do
        unless args.size == xs.size do throwError "Wrong full provider arity {head}"
        for n in names do
          let mut count : Nat := 0
          for i in [:xs.size] do
            let d ← xs[i]!.fvarId!.getDecl
            if d.userName == n then
              unless args[i]! == (← getInput inputs n) do throwError "Changed provider position {head}.{n}"
              count := count+1
          unless count == 1 do throwError "Missing unique provider position {head}.{n}"
      logInfo m!"FEIT_FINITE_EXACT_PROVIDER {head}: named={names.size}; {e}"
    let namedArg (e : Expr) (n : Name) : MetaM Expr := do
      let some head := e.getAppFn'.constName? | throwError "Expected provider constant"
      let ci ← getConstInfo head
      forallTelescope ci.type fun xs _ => do
        let args := e.getAppArgs
        unless args.size == xs.size do throwError "Expected full provider application {head}"
        for i in [:xs.size] do
          let d ← xs[i]!.fvarId!.getDecl
          if d.userName == n then return args[i]!
        throwError "Missing provider argument {head}.{n}"
    let actualOrbit (inputs : Array (Name × Expr)) : MetaM (Expr × Expr) := do
      let cg ← getInput inputs `classGeometry
      forallTelescope (← inferType cg) fun xs _ => do
        unless xs.size == 1 do throwError "Wrong class-geometry family domain"
        let ct ← inferType xs[0]!
        let args := ct.getAppArgs
        unless ct.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRationalClassesR67.RationalConjugate && args.size == 4 do
          throwError "Class geometry is not over the actual rational geometric orbit"
        let F := args[2]!
        let a := args[3]!
        exactNamed inputs F `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius
          #[`K, `Spin, `alpha, `beta, `FS, `hFS, `FT, `hterminal]
        let aa := a.getAppArgs
        unless a.getAppFn'.isConstOf `DFunLike.coe && aa.size >= 2 && aa.back! == (← getInput inputs `uSpin) do
          throwError "Original unipotent is not the same spin image"
        let spinMap := aa[aa.size-2]!
        unless spinMap.getAppFn'.isConstOf `Feit.OddDOriginalBoundaryCoordinatesR57.spin do
          throwError "Wrong literal spin inclusion"
        let terminal ← namedArg spinMap `j
        exactNamed inputs terminal `Feit.OddDOriginalRepeatedRegularCentralizerR67.terminalCentreMap
          #[`K, `Spin, `alpha, `beta]
        unless (← namedArg spinMap `H) == (← getInput inputs `Spin) do throwError "Changed spin group"
        logInfo m!"FEIT_FINITE_ACTUAL_ORBIT: {ct}"
        return (F,a)
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array (Name × Expr)) (lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Finite-Taylor main telescope exceeded160 nodes"
      | fuel+1 =>
        match e with
        | .forallE n t b bi =>
          if forbidden.contains n then throwError "Supplied original component or total outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            visit fuel (b.instantiate1 x) (inputs.push (n,x)) lets
        | .mdata _ b => visit fuel b inputs lets
        | .letE n t value b _ =>
          logInfo m!"FEIT_FINITE_TYPE_LET {n}: {t} := {value}"
          visit fuel (b.instantiate1 value) inputs (lets+1)
        | _ =>
          unless inputs.size == 101 do throwError "Expected101 original and Taylor inputs, got{inputs.size}"
          for n in required do
            unless (inputs.filter (fun p => p.1 == n)).size == 1 do throwError "Expected one input {n}"
          let (F,a) ← actualOrbit inputs
          let subgroup ← mkAppM `Feit.OddDOriginalRepeatedFiniteTaylorR67.fixedGroup #[F]
          let inclusion ← mkAppM `Subgroup.subtype #[subgroup]
          let it ← inferType inclusion
          unless it.getAppFn'.isConstOf `MonoidHom do throwError "Fixed subgroup inclusion has wrong type"
          let actualG := it.getAppArgs[0]!
          let rho ← getInput inputs `rho
          let rt ← inferType rho
          unless rt.getAppFn'.isConstOf `Feit.Irr && rt.getAppArgs.size == 2 do throwError "Expected actual irreducible rho"
          unless ← isDefEq rt.getAppArgs[0]! actualG do throwError "rho is not on the SAME fixed subgroup"
          let actualO ← mkAppM `Feit.OddDOriginalRepeatedFiniteTaylorR67.rationalClassFibre #[F,a]
          let actualCarrier ← mkAppM `Subtype #[actualO]
          let r ← getInput inputs `r
          forallTelescope (← inferType r) fun xs codomain => do
            unless xs.size == 1 do throwError "Representative map has wrong arity"
            unless ← isDefEq (← inferType xs[0]!) actualCarrier do throwError "Wrong literal rational-class fibre"
            unless ← isDefEq codomain actualG do throwError "Representative map leaves SAME fixed subgroup"
          logInfo m!"FEIT_FINITE_EXACT_GROUP_AND_FIBRE: group={actualG}; fibre={actualO}; rho={rho}"
          let ea := e.getAppArgs
          unless e.getAppFn'.isConstOf `Eq && ea.size == 3 && ea[0]!.isConstOf `Nat do
            throwError "Expected literal natural projector total equality"
          let rhs := mkApp2 (mkConst `Nat.pow) (mkNatLit 2)
            (mkApp2 (mkConst `Nat.sub) (← getInput inputs `t) (mkNatLit 1))
          unless ← isDefEq ea[2]! rhs do throwError "Wrong repeated-parts total exponent"
          unless ea[1]!.getAppFn'.isConstOf `Finset.sum do throwError "Total is not the literal finite sum"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={inputs.size}; required={required.size}; typeLets={lets}"
    visit 160 info.type #[] 0
    let some value := info.value? (allowOpaque := true) | throwError "Missing original finite-Taylor body"
    lambdaLetTelescope value fun initial wrapped => do
      unless wrapped.getAppFn'.isConstOf `id && wrapped.getAppArgs.size == 2 do
        throwError "Expected exact stored change-proof id wrapper"
      logInfo m!"FEIT_FINITE_PROOF_ID_WRAPPER: head=id; arguments=2; initialLocals={initial.size}"
      lambdaLetTelescope wrapped.getAppArgs[1]! fun remaining body => do
        let xs := initial ++ remaining
        let mut inputs : Array (Name × Expr) := #[]
        let mut roots : List Expr := [body]
        let mut ordinaryCount : Nat := 0
        for x in xs do
          let d ← x.fvarId!.getDecl
          inputs := inputs.push (d.userName,x)
          if let some v := d.value? (allowNondep := true) then
            roots := v :: roots
            logInfo m!"FEIT_FINITE_STORED_LOCAL {d.userName}: {d.type} := {v}"
          else ordinaryCount := ordinaryCount+1
        unless ordinaryCount == 101 do throwError "Stored original proof has wrong number of ordinary inputs"
        let (F,a) ← actualOrbit inputs
        let r ← getInput inputs `r
        let hr ← getInput inputs `hr
        let actualO ← mkAppM `Feit.OddDOriginalRepeatedFiniteTaylorR67.rationalClassFibre #[F,a]
        let rhoType ← inferType (← getInput inputs `rho)
        let actualG := rhoType.getAppArgs[0]!
        let Taylor := `Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total
        let pairs := (inputs.filter (fun p => #[`rho, `r, `hr, `s, `t, `Ac, `pc, `Fc, `hc, `c0,
          `Drho, `Gamma, `Y, `hTaylor, `hY, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `hst,
          `Dcusp, `DA, `OG, `OH, `Ocusp, `g, `h, `c, `num, `den, `a,
          `hCusp, `hHook, `hg, `hh, `hOG, `hOH, `hJordan].contains p.1)) ++
          #[(`G,actualG),(`O,actualO),(`U,(← getInput inputs `Uc))]
        exactNamed pairs body Taylor (pairs.map (·.1))
        for n in #[`Ac, `pc, `Fc, `hc, `c0] do
          let x ← getInput inputs n
          let d ← x.fvarId!.getDecl
          unless (d.value? (allowNondep := true)).isSome do throwError "Component data supplied instead of constructed: {n}"
        let parent := `Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs
        let mut pending := roots
        let mut seen : Std.HashSet ExprStructEq := {}
        let mut fuel := 65536
        let mut count : Nat := 0
        while let e :: rest := pending do
          pending := rest
          let key := ExprStructEq.mk e
          if !seen.contains key then
            if fuel == 0 then throwError "Finite class parent scan exceeded65536 nodes"
            fuel := fuel-1
            seen := seen.insert key
            if e.getAppFn'.isConstOf parent && e.getAppArgs.size == 67 then
              exactNamed inputs e parent originalNames
              let q ← namedArg e `c
              let qInputs := #[(`F,F),(`a,a),(`r,r),(`hr,hr)]
              exactNamed qInputs q `Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative #[`F, `a, `r, `hr]
              count := count+1
            else
              match e with
              | .app f a => pending := f :: a :: pending
              | .lam _ t b _ | .forallE _ t b _ => pending := t :: b :: pending
              | .letE _ t v b _ => pending := t :: v :: b :: pending
              | .mdata _ b | .proj _ _ b => pending := b :: pending
              | _ => pure ()
        unless count > 0 do throwError "No SAME original all-class application in stored construction"
        logInfo m!"FEIT_FINITE_PARENT_APPLICATION_PASS: parent={parent}; count={count}; ordinaryInputs={ordinaryCount}; originalPositions={originalNames.size}"
        logInfo m!"FEIT_FINITE_TAYLOR_APPLICATION_PASS: {body}"

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedFiniteTaylorR67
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
      (`Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total,
        #[`Feit.OddDOriginalRepeatedFiniteTaylorR67.rationalClassFibre,
          `Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative,
          `Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass,
          `Feit.OddDOriginalRepeatedRationalClassesR67.rationalComponentFrobenius,
          `Feit.OddDOriginalRepeatedRationalClassesR67.rational_component_normal,
          `Feit.characterInnerProduct,
          `Module.finrank,
          `Feit.IsotypicStabilizerTraceR2.space], false),
      (`Feit.OddDOriginalRepeatedFiniteTaylorR67.original_finite_y1_projector_total,
        #[`Feit.OddDOriginalRepeatedRationalClassesR67.original_all_rational_component_inputs,
          `Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total,
          `Classical.choose,
          `Classical.choose_spec], true),
      (`Feit.OddDOriginalRepeatedFiniteTaylorR67.representative_in_geometric_class,
        #[`ConjClasses.map,
          `ConjClasses.mk_eq_mk_iff_isConj], true),
      (`Feit.OddDOriginalRepeatedFiniteTaylorR67.finiteRepresentative,
        #[`Feit.OddDOriginalRepeatedFiniteTaylorR67.representative_in_geometric_class], true),
      (`Feit.OddDOriginalRepeatedFiniteTaylorR67.baseClass,
        #[`ConjClasses.mk], true)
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
      logInfo m!"FEIT_FINITE_PROVIDER_PASS {label}: {providers}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedFiniteTaylorR67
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
