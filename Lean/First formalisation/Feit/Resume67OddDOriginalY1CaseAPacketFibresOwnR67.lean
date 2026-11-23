import Feit.AxiomGate
import Feit.OddDOriginalY1CaseAPacketFibresR67

/-! Strict audit of the original Case A packet/fibre deduction. The SAME
Taylor-selected class, GIVEN chi and constructed q/T0 are exposed. The seven
outer lets remain constructions, and all sixteen output clauses are printed.
Head and occurrence checks below are explicitly supplemented by full source
and actual output review of ordered arguments. No proof or parent is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let target := `Feit.OddDOriginalY1CaseAPacketFibresR67.original_same_selected_case_A_packet_fibres
  let info ← getConstInfo target
  let some value := info.value? (allowOpaque := true) | throwError "Missing selected stored value"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
      !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
      !value.hasMVar && !value.hasFVar do
    throwError "Selected TYPE/VALUE contains a placeholder or free variable"
  logInfo m!"FEIT_STRUCTURAL {target} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {target}: {← Lean.collectAxioms target}"

feit_assert_module_axioms Feit.OddDOriginalY1CaseAPacketFibresR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1CaseAPacketFibresR67.original_same_selected_case_A_packet_fibres
feit_report_type Feit.OddDOriginalY1CaseAPacketFibresR67.original_same_selected_case_A_packet_fibres
#print Feit.OddDOriginalY1CaseAPacketFibresR67.original_same_selected_case_A_packet_fibres

run_cmd do
  let moduleName := `Feit.OddDOriginalY1CaseAPacketFibresR67
  for suffix in #[`selected_projector_saturates_restriction,
      `restriction_coefficients_from_selected, `volume_scalar_fixed, `centre_torus_fixed] do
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
  let moduleName := `Feit.OddDOriginalY1CaseAPacketFibresR67
  let privateName (n : Name) := Lean.mkPrivateNameCore moduleName (moduleName ++ n)
  let dimensionSum := Lean.mkPrivateNameCore `Feit.OddDOriginalY1SelectedACSeparationR67
    `Feit.OddDOriginalY1SelectedACSeparationR67.actual_projector_dimension_sum
  let packetCount := Lean.mkPrivateNameCore `Feit.OddDOriginalY0PacketFourR66
    `Feit.OddDOriginalY0PacketFourR66.packet_card_eq_selftwists_of_coefficients
  let quotientFactor := Lean.mkPrivateNameCore `Feit.OddDOriginalY0DiagonalPacketR66
    `Feit.OddDOriginalY0DiagonalPacketR66.factor_actual_quotient
  for declaration in #[dimensionSum, packetCount, quotientFactor] do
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
      (`Feit.OddDOriginalY1CaseAPacketFibresR67.original_same_selected_case_A_packet_fibres,
        #[`Feit.OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport,
          `Feit.OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated,
          privateName `selected_projector_saturates_restriction,
          privateName `restriction_coefficients_from_selected,
          packetCount, `Feit.OddDOriginalComponentTwistsR55.original_self_twists_card,
          `Feit.OddDOriginalDiagonalAmbientR57.original_ambient_data, quotientFactor]),
      (privateName `selected_projector_saturates_restriction, #[dimensionSum]),
      (privateName `restriction_coefficients_from_selected,
        #[`Feit.OrdinaryCliffordOrbitR3.constituents_conjugate,
          `Feit.OrdinaryCliffordOrbitR3.pairing_conjugate])] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual consumer {declaration}"
    for dependency in dependencies do
      unless (Expr.find? (fun e => e.isConstOf dependency) value).isSome do
        throwError "Missing retained direct provider {dependency} from {declaration}"
      logInfo m!"FEIT_DIRECT_PROVIDER {declaration}: {dependency}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY1CaseAPacketFibresR67.original_same_selected_case_A_packet_fibres
    let info ← getConstInfo target
    let moduleName := `Feit.OddDOriginalY1CaseAPacketFibresR67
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
              `hzero, `hkernel, `hq, `hinc, `hxiOne].contains n then
            throwError "Unexpected supplied selection/packet/outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_PACKET_BINDER {n}: {t}"
            visit fuel (body.instantiate1 x) (xs.push (n,x)) lets (count+1)
        | .letE n t value body nondep =>
          unless contexts.contains n do throwError "Unexpected constructed context {n}"
          let provider := if n == `selected then
              `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass
            else if n == `hHzReg then Lean.mkPrivateNameCore moduleName (moduleName ++ `volume_scalar_fixed)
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
              for _ in [:15] do
                unless tail.getAppFn'.isConstOf ``And && tail.getAppArgs.size == 2 do
                  throwError "Expected exact16 output clauses"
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
              logInfo m!"FEIT_PACKET_CONTEXT_RESULT_PASS foralls={count} lets={lets.size} witnesses=3 clauses=16"
          witnesses 3 e #[]
    visit 256 info.type #[] #[] 0

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1CaseAPacketFibresR67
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
