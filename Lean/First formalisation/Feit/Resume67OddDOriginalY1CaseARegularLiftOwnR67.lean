import Feit.AxiomGate
import Feit.OddDOriginalY1CaseARegularLiftR67

/-! Strict audit of the SAME original Case A rational regular-lift deduction. The SAME
Taylor-selected class, GIVEN chi and constructed q/T0 are exposed. The seven
outer lets remain constructions, and all twenty output clauses are printed.
Head and occurrence checks below are explicitly supplemented by full source
and actual output review of ordered arguments. No proof or parent is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let target := `Feit.OddDOriginalY1CaseARegularLiftR67.original_same_selected_case_A_regular_lift
  let info ← getConstInfo target
  let some value := info.value? (allowOpaque := true) | throwError "Missing selected stored value"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
      !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
      !value.hasMVar && !value.hasFVar do
    throwError "Selected TYPE/VALUE contains a placeholder or free variable"
  logInfo m!"FEIT_STRUCTURAL {target} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {target}: {← Lean.collectAxioms target}"

feit_assert_module_axioms Feit.OddDOriginalY1CaseARegularLiftR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1CaseARegularLiftR67.original_same_selected_case_A_regular_lift
feit_report_type Feit.OddDOriginalY1CaseARegularLiftR67.original_same_selected_case_A_regular_lift
#print Feit.OddDOriginalY1CaseARegularLiftR67.original_same_selected_case_A_regular_lift

run_cmd do
  let moduleName := `Feit.OddDOriginalY1CaseARegularLiftR67
  for suffix in #[`regular_lift_of_adjoint_fixed] do
    let declaration := Lean.mkPrivateNameCore moduleName (moduleName ++ suffix)
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing subordinate proof {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Subordinate TYPE/VALUE failed raw flags {declaration}"
    logInfo m!"FEIT_PRIVATE_TYPE {declaration}: {info.type}"
    logInfo m!"FEIT_PRIVATE_VALUE {declaration}: {value}"

run_cmd do
  let moduleName := `Feit.OddDOriginalY1CaseARegularLiftR67
  let privateName (n : Name) := Lean.mkPrivateNameCore moduleName (moduleName ++ n)
  let parentModule := `Feit.OddDOriginalY1CaseAPacketFibresR67
  let volumeFixed := Lean.mkPrivateNameCore parentModule (parentModule ++ `volume_scalar_fixed)
  let torusFixed := Lean.mkPrivateNameCore parentModule (parentModule ++ `centre_torus_fixed)
  for declaration in #[volumeFixed, torusFixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing cached exact provider {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Cached provider failed raw flags {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected cached provider axiom {a}"
    logInfo m!"FEIT_CACHED_PROVIDER_TYPE {declaration}: {info.type}"
    logInfo m!"FEIT_CACHED_PROVIDER_AXIOMS {declaration}: {axioms}"
  for (declaration, dependencies) in #[
      (`Feit.OddDOriginalY1CaseARegularLiftR67.original_same_selected_case_A_regular_lift,
        #[`Feit.OddDOriginalY1CaseALiteralPairOrbitsR67.original_same_selected_case_A_literal_pair_orbits,
          privateName `regular_lift_of_adjoint_fixed]),
      (privateName `regular_lift_of_adjoint_fixed, #[`QuotientGroup.eq_iff_div_mem])] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual consumer {declaration}"
    for dependency in dependencies do
      unless (Expr.find? (fun e => e.isConstOf dependency) value).isSome do
        throwError "Missing retained direct provider {dependency} from {declaration}"
      logInfo m!"FEIT_DIRECT_PROVIDER {declaration}: {dependency}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY1CaseARegularLiftR67.original_same_selected_case_A_regular_lift
    let info ← getConstInfo target
    let moduleName := `Feit.OddDOriginalY1CaseARegularLiftR67
    let contexts : Array Name := #[`selected, `Uin, `thetaN, `hHzReg, `hfReg, `q, `T0]
    let required : Array Name := #[`G, `rho, `O, `r, `hr, `s, `Ac, `pc, `Fc, `hc,
      `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR,
      `hs, `hCusp, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `N, `hUN, `chi, `hchi,
      `H, `T, `j, `FH, `FT, `FZ, `hFZ, `hjF, `model, `hN, `hU, `hroot,
      `zH, `hVolume, `hSigned, `hnegative, `caseSign, `hCase,
      `hAbelian, `AComp, `OL, `JL, `ZD, `Ddual, `kComp, `gComp, `graphComp,
      `dualComp, `oddComp, `cusp, `staircase, `hcoordinates, `hkComp, `hgComp,
      `hcusp, `hstaircase, `iota, `Fdual, `sDual, `lineEquiv, `scalar,
      `representative, `character, `hfixedComp, `hrepresentative, `hconjugation,
      `hcentralComp, `hclass, `hscalarNormalForm, `hscalar, `hRho,
      `omegaReg, `hwReg, `hwzReg, `hwordsReg, `hHwReg, `hLangH, `hLangT]
    let contains (body needle : Expr) := (Expr.find? (· == needle) body).isSome
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some p := xs.find? (fun p => p.1 == n) | throwError "Missing SAME object {n}"
      return p.2
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr))
        (lets : Array Name) (count : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Original packet/fibre telescope exceeds256 outer nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if contexts.contains n || #[`xi, `g0, `e, `hcard, `hpacket, `hfree,
              `hunique, `hactor, `hpos, `hposN, `htotal, `hxiD, `hcoeffOne,
              `hzero, `hkernel, `hq, `hinc, `hxiOne, `htransport, `horbit,
              `hfix, `hinner, `hAtlas, `hfieldPair, `hgraphPair,
              `hRationalLift, `hAdjointLift, `hSurjectiveFixed].contains n then
            throwError "Unexpected supplied selection/packet/outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_PACKET_BINDER {n}: {t}"
            visit fuel (body.instantiate1 x) (xs.push (n,x)) lets (count+1)
        | .letE n t value body nondep =>
          unless contexts.contains n do throwError "Unexpected constructed context {n}"
          let provider := if n == `selected then
              `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass
            else if n == `hHzReg then Lean.mkPrivateNameCore
              `Feit.OddDOriginalY1CaseAPacketFibresR67
              `Feit.OddDOriginalY1CaseAPacketFibresR67.volume_scalar_fixed
            else if n == `hfReg then `Feit.OddDOriginalDiagonalQuotientR57.diagonal_fixed
            else if n == `q then `MonoidHom.comp
            else if n == `T0 then `Subgroup.comap
            else Name.anonymous
          if provider != Name.anonymous then
            unless value.getAppFn'.isConstOf provider do
              throwError "Wrong constructed provider for {n}"
          if n == `q || n == `T0 then
            let actualModel ← get xs `model
            unless contains value actualModel do throwError "q/T0 not on SAME original model"
            let expected := if n == `q then `Feit.OddDOriginalDiagonalQuotientR57.boundary
              else `Feit.OddDOriginalDiagonalQuotientR57.torusImage
            unless (Expr.find? (fun x => x.isConstOf expected) value).isSome do
              throwError "q/T0 lacks literal original boundary/torus image"
            for input in #[`j, `FH, `FT, `hfReg] do
              unless contains value (← get xs input) do throwError "q/T0 lacks SAME input {input}"
          logInfo m!"FEIT_PACKET_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            visit fuel (body.instantiate1 x) (xs.push (n,x)) (lets.push n) count
        | .mdata _ body => visit fuel body xs lets count
        | _ =>
          unless count == 158 && lets == contexts do
            throwError "Expected158 original foralls and exact7 ordered constructed lets, got {count}/{lets}"
          for n in required do
            unless (xs.filter (fun p => p.1 == n)).size == 1 do
              throwError "Expected exactly one original named input {n}"
          let givenChi ← get xs `chi
          let originalN ← get xs `N
          let originalRho ← get xs `rho
          let inclusion ← mkAppM ``Subgroup.subtype #[originalN]
          let expectedAbove ← mkAppM ``Feit.Irr.LiesAbove #[inclusion,givenChi,originalRho]
          unless ← isDefEq (← inferType (← get xs `hchi)) expectedAbove do
            throwError "hchi not occurrence of GIVEN chi under SAME rho"
          let rec witnesses (left : Nat) (result : Expr) (ws : Array Expr) : MetaM Unit := do
            match left with
            | count + 1 =>
              unless result.getAppFn'.isConstOf ``Exists && result.getAppArgs.size == 2 do
                throwError "Expected internally produced xi/g/e"
              match result.getAppArgs[1]! with
              | .lam n t b bi =>
                if ws.size == 0 then
                  unless ← isDefEq t (← inferType givenChi) do throwError "xi not SAME Irr N"
                if ws.size == 1 then
                  unless ← isDefEq t (← get xs `G) do throwError "g not SAME original G"
                if ws.size == 2 then
                  unless t.getAppFn'.isConstOf ``Equiv do throwError "Expected packet equivalence e"
                  unless (Expr.find? (fun x => x.isConstOf `Feit.OrdinaryCyclicPacketSumR6.Packet) t).isSome do
                    throwError "Equivalence must target actual ordinary packet"
                  for input in #[`j, `N, `rho] do
                    unless contains t (← get xs input) do throwError "Equivalence lacks SAME input {input}"
                withLocalDecl n bi t fun w => do
                  logInfo m!"FEIT_PACKET_WITNESS {n}: {t}"
                  witnesses count (b.instantiate1 w) (ws.push w)
              | _ => throwError "Expected existential predicate lambda"
            | 0 =>
              let mut tail := result
              let mut clauses : Array Expr := #[]
              for _ in [:19] do
                unless tail.getAppFn'.isConstOf ``And && tail.getAppArgs.size == 2 do
                  throwError "Expected exact20 output clauses"
                clauses := clauses.push tail.getAppArgs[0]!
                tail := tail.getAppArgs[1]!
              clauses := clauses.push tail
              for i in [:clauses.size] do
                logInfo m!"FEIT_PACKET_RESULT_CLAUSE {i}: {clauses[i]!}"
              let xi := ws[0]!
              let g := ws[1]!
              let eqv := ws[2]!
              unless ← isDefEq clauses[0]! (← mkAppM ``Feit.Irr.LiesAbove #[inclusion,xi,originalRho]) do
                throwError "First conclusion not SAME selected xi occurrence"
              let radicalInclusion ← mkAppM ``Subgroup.subtype #[← get xs `Uin]
              let expectedTheta ← mkAppM ``Feit.Irr.LiesAbove
                #[radicalInclusion, ← get xs `thetaN, xi]
              unless ← isDefEq clauses[1]! expectedTheta do
                throwError "Theta occurrence not SAME constructed Uin/thetaN and xi"
              for i in #[2,3,5,6,9,11,15] do
                unless clauses[i]!.getAppFn'.isConstOf ``Eq do throwError "Expected equality clause {i}"
              for i in #[4,7,8,13,14] do
                unless clauses[i]!.isForall do throwError "Expected universal clause {i}"
              unless clauses[2]!.getAppArgs[2]! == givenChi &&
                  contains clauses[2]! xi && contains clauses[2]! g do
                throwError "Conjugate witness does not give SAME GIVEN chi"
              unless clauses[9]!.getAppArgs[2]! == mkNatLit 4 do throwError "Packet cardinality not4"
              unless clauses[10]!.getAppFn'.isConstOf ``Function.Surjective do
                throwError "Expected derived q surjectivity"
              let q ← get xs `q
              let torus ← get xs `T0
              unless contains clauses[10]! q do throwError "Surjectivity not SAME q"
              let kernel ← mkAppM ``MonoidHom.ker #[q]
              let join ← mkAppM ``Max.max #[originalN,torus]
              unless ← isDefEq clauses[11]! (← mkEq kernel join) do
                throwError "Kernel not SAME q.ker=N sup T0"
              let centre ← mkAppOptM ``Subgroup.center #[some (← get xs `G), none]
              unless ← isDefEq clauses[12]! (← mkAppM ``LE.le #[torus,centre]) do
                throwError "Central subgroup not SAME T0"
              for i in #[13,15] do
                unless contains clauses[i]! eqv && contains clauses[i]! q do
                  throwError "Packet evaluation lacks SAME e/q"
              unless contains clauses[14]! xi && contains clauses[14]! q do
                throwError "Fibre equality lacks SAME xi/q"
              unless clauses[15]!.getAppArgs[2]! == givenChi && contains clauses[15]! g do
                throwError "Final packet evaluation not SAME GIVEN chi/g"
              let chiType ← inferType givenChi
              unless chiType.getAppFn'.isConstOf ``Feit.Irr do
                throwError "Expected GIVEN chi in literal Irr N"
              let normalType := chiType.getAppArgs[0]!
              let actualU ← get xs `Uin
              let actualTheta ← get xs `thetaN
              for i in #[16,17,18] do
                unless clauses[i]!.isForall do throwError "Expected canonical-pair universal clause {i}"
                for object in #[originalN,actualU,actualTheta] do
                  unless contains clauses[i]! object do
                    throwError "New canonical-pair result lacks SAME N/U/theta at {i}"
              forallTelescope clauses[16]! fun ys body => do
                unless ys.size == 3 && body.getAppFn'.isConstOf ``Iff do
                  throwError "Expected a,tau,occurrence then positivity iff constituent equality"
                let rhs := body.getAppArgs[1]!
                unless rhs.getAppFn'.isConstOf ``Eq && rhs.getAppArgs[1]! == ys[1]! &&
                    contains rhs ys[0]! && contains rhs xi do
                  throwError "Transported positive constituent not SAME tau/conjugator/xi"
                unless (Expr.find? (fun x => x.isConstOf `Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta)
                    body.getAppArgs[0]!).isSome do
                  throwError "Transported positive projector lacks literal conjugatedTheta"
              forallTelescope clauses[17]! fun ys body => do
                unless ys.size == 2 && body.getAppFn'.isConstOf ``Iff do
                  throwError "Expected exact two-conjugator diagonal-fibre equivalence"
                let lhs := body.getAppArgs[0]!
                let rhs := body.getAppArgs[1]!
                unless lhs.getAppFn'.isConstOf ``Eq && contains lhs q &&
                    contains lhs ys[0]! && contains lhs ys[1]! && rhs.getAppFn'.isConstOf ``Exists do
                  throwError "Literal N-pair orbit not attached to SAME q/a/b"
                match rhs.getAppArgs[1]! with
                | .lam _ t _ _ =>
                  unless ← isDefEq t normalType do
                    throwError "Fibre-orbit conjugator is not in SAME N"
                | _ => throwError "Expected N-orbit existential predicate"
                unless (Expr.find? (fun x => x.isConstOf
                    `Feit.OrdinarySelectedPairInertiaR6.ambientPairStabilizer) rhs).isSome do
                  throwError "Expected literal ambient pair stabilizer"
              forallTelescope clauses[18]! fun ys body => do
                unless ys.size == 3 && body.getAppFn'.isConstOf ``And do
                  throwError "Expected canonical class, conjugator and positivity then two conclusions"
                let lhs := body.getAppArgs[0]!
                let rhs := body.getAppArgs[1]!
                unless lhs.getAppFn'.isConstOf ``Eq && lhs.getAppArgs[1]! == ys[0]! &&
                    contains lhs (← get xs `selected) do
                  throwError "Canonical class conclusion not SAME selected class"
                unless contains (← inferType ys[2]!) givenChi do
                  throwError "Canonical positivity not for GIVEN chi"
                unless rhs.getAppFn'.isConstOf ``Exists && contains rhs g && contains rhs ys[1]! &&
                    (Expr.find? (fun x => x.isConstOf
                      `Feit.OrdinarySelectedPairInertiaR6.ambientPairStabilizer) rhs).isSome do
                  throwError "GIVEN chi N-orbit not at SAME g and literal pair"
                match rhs.getAppArgs[1]! with
                | .lam _ t _ _ =>
                  unless ← isDefEq t normalType do
                    throwError "GIVEN chi orbit conjugator is not in SAME N"
                | _ => throwError "Expected GIVEN chi N-orbit existential predicate"
              forallTelescope clauses[19]! fun ys body => do
                unless ys.size == 2 && body.getAppFn'.isConstOf ``Exists do
                  throwError "Expected original representative, adjoint-fixed equality and two lift witnesses"
                let originalH ← get xs `H
                let originalT ← get xs `T
                let actualFH ← get xs `FH
                let actualModel ← get xs `model
                unless ← isDefEq (← inferType ys[0]!) originalH do
                  throwError "Adjoint representative not in SAME H"
                let centreH ← mkAppOptM ``Subgroup.center #[some originalH, none]
                let adjointProjection ← mkAppOptM ``QuotientGroup.mk' #[none,none,some centreH,none]
                let imageH ← mkAppM ``DFunLike.coe #[actualFH,ys[0]!]
                let lhsH ← mkAppM ``DFunLike.coe #[adjointProjection,imageH]
                let rhsH ← mkAppM ``DFunLike.coe #[adjointProjection,ys[0]!]
                unless ← isDefEq (← inferType ys[1]!) (← mkEq lhsH rhsH) do
                  throwError "Adjoint fixedness not exact SAME FH/centre/representative equality"
                match body.getAppArgs[1]! with
                | .lam n t b bi =>
                  unless ← isDefEq t (← get xs `G) do
                    throwError "Regular lift witness not in SAME original G"
                  withLocalDecl n bi t fun a => do
                    let second := b.instantiate1 a
                    unless second.getAppFn'.isConstOf ``Exists do
                      throwError "Missing original torus correction witness"
                    match second.getAppArgs[1]! with
                    | .lam nt tt bt bit =>
                      unless ← isDefEq tt originalT do
                        throwError "Correction witness not in SAME original torus T"
                      withLocalDecl nt bit tt fun torusPoint => do
                        let result := bt.instantiate1 torusPoint
                        let fixedPoint ← mkAppM ``DFunLike.coe #[actualModel,a]
                        let quotientValue ← mkAppM ``Subtype.val #[fixedPoint]
                        let diagonal ← mkAppM ``Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel
                          #[← get xs `j]
                        let projection ← mkAppOptM ``QuotientGroup.mk' #[none,none,some diagonal,none]
                        let pair ← mkAppM ``Prod.mk #[ys[0]!,torusPoint]
                        let expectedValue ← mkAppM ``DFunLike.coe #[projection,pair]
                        unless ← isDefEq result (← mkEq quotientValue expectedValue) do
                          throwError "Lift not exact SAME model/antidiagonal/(representative,torus) equality"
                    | _ => throwError "Missing torus existential lambda"
                | _ => throwError "Missing regular-group existential lambda"
              logInfo m!"FEIT_REGULAR_LIFT_RESULT_PASS same_model_adjoint_torus=true inherited=19 new=1"
              logInfo m!"FEIT_CANONICAL_PAIR_RESULT_PASS same_selected_given_chi=true inherited=16 new=3"
              logInfo m!"FEIT_PACKET_CONTEXT_RESULT_PASS foralls={count} lets={lets.size} witnesses=3 clauses=20"
          witnesses 3 e #[]
    visit 256 info.type #[] #[] 0

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1CaseARegularLiftR67
  let some moduleIndex := environment.getModuleIdx? moduleName | throwError "Missing target module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]? | throwError "Missing target module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE contains placeholder/free variable {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module VALUE contains placeholder/free variable {declaration}"
      logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => logInfo m!"FEIT_INTRINSIC_TYPE_ONLY {declaration}"
      | _ => throwError "Missing complete-inventory value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
