import Feit.AxiomGate
import Feit.OddDOriginalY1FullKappaPacketR67

/-! Strict audit of the original nonexceptional full-kappa packet join.
All selected/module type and value placeholder/metavariable/free-variable
checks remain mandatory. The exact SAME chi/rho/N/sigma result is reconstructed
after the full nonreducing telescope. Name controls are literal structural
checks, not a semantic detector of outcome assumptions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1FullKappaPacketR67.original_full_kappa_packet] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalY1FullKappaPacketR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1FullKappaPacketR67.original_full_kappa_packet
feit_report_type Feit.OddDOriginalY1FullKappaPacketR67.original_full_kappa_packet
#print Feit.OddDOriginalY1FullKappaPacketR67.original_full_kappa_packet

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalY1FullKappaPacketR67.original_full_kappa_packet
    let info ← getConstInfo declaration
    unless ← isProp info.type do throwError "Expected full-kappa packet theorem"
    let required : Array Name := #[`K, `p, `f, `ζ, `hζ, `hq, `s, `c, `first, `hc, `V, `B, `Q, `hQ, `hPermQ, `SO, `hSO, `reflection, `hReflection, `A, `iota, `hIota, `hSquare, `hAnti, `H, `cliff, `hCliff, `zDual, `hScalar, `natCover, `hNatural, `hEvenWord, `b, `T, `bPrime, `R, `hB, `hT, `hPrime, `hFactor, `FqSpin, `Phi, `hPhiScalar, `hPhiBasis, `hCliffF, `σ, `hσ, `σV, `hσB, `FqNat, `hFqNat, `hCoverF, `tNat, `hS, `hSPlus, `hSMinus, `hSE, `hSJ, `D, `pi, `hPiMinus, `sDual, `hParameter, `x, `tau, `hCuspidal, `hcase, `F0Nat, `FNat, `F, `hs4, `Dtilde, `G, `Ftilde, `q, `hfixedLift, `hkernelCentral, `sTilde, `hqs, `hFsTilde, `Rdual, `hRdual, `hcommon, `Tdual, `hsT, `hkernelT, `isMaxSplit, `hTdual, `hTtransport, `hGM, `O, `J, `HO, `HJ, `orthogonal, `typeA, `hOrthogonal, `hTypeA, `graph, `graphGroup, `hGraph, `dual, `hDual, `cusp, `staircase, `hCuspGraph, `hCuspRat, `hStaircaseRat, `coefficientO, `coefficientJ, `coefficientTuple, `hCoefficientO, `hCoefficientJ, `hCoefficientTuple, `transport, `hTransport, `N, `lineEquiv, `character, `hG, `hN, `chi, `z0, `omega, `hz02, `hz0ne, `hcomplex, `hSV, `hConjugation, `hCentral, `rho, `hrho, `hchi, `hF0, `hF, `hFDual, `sigma, `hfix]
    let contexts : Array Name := #[`P, `W, `k, `h, `g, `r]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some pair := xs.find? (fun pair => pair.1 == n)
        | throwError "Missing SAME-object input {n}"
      return pair.2
    let checkResult (e : Expr) (xs : Array (Name × Expr)) : MetaM Unit := do
      let actualG ← get xs `G
      let actualN ← get xs `N
      let actualChi ← get xs `chi
      let actualRho ← get xs `rho
      let actualHG ← get xs `hG
      let actualHN ← get xs `hN
      let actualSigma ← get xs `sigma
      let actualHChi ← get xs `hchi
      let inclusion ← mkAppM ``Subgroup.subtype #[actualN]
      let chiDomain ← inferType actualChi
      let nSet ← mkAppM ``SetLike.coe #[actualN]
      let nCarrier ← mkAppM ``Subtype #[nSet]
      let originalAbove ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, actualChi, actualRho]
      unless ← isDefEq (← inferType actualHChi) originalAbove do
        throwError "Input hchi is not the SAME original restriction relation"
      unless e.getAppFn'.isConstOf ``Exists do throwError "Expected quotient-line existential"
      let args := e.getAppArgs
      unless args.size == 2 do throwError "Unexpected quotient-line existential"
      let nuType := args[0]!
      unless nuType.getAppFn'.isConstOf ``MonoidHom do
        throwError "Quotient line is not a MonoidHom"
      let nuArgs := nuType.getAppArgs
      unless nuArgs.size > 0 do throwError "Missing quotient-line carrier"
      unless ← isDefEq nuArgs[0]! actualG do throwError "Line carrier is not SAME G"
      let .lam _ _ body _ := args[1]! | throwError "Expected literal line predicate"
      withLocalDeclD `nu nuType fun nu => do
        let trivial ← withLocalDeclD `n nCarrier fun n => do
          let nG ← mkAppM ``DFunLike.coe #[inclusion, n]
          let applied ← mkAppM ``DFunLike.coe #[nu, nG]
          let one ← mkAppOptM ``OfNat.ofNat
            #[some (← inferType applied), some (mkNatLit 1), none]
          let equation ← mkEq applied one
          mkForallFVars #[n] equation
        let conjugate ← mkAppM ``Feit.Irr.galoisConjugate #[actualHG, actualSigma, actualRho]
        let twisted ← mkAppM ``Feit.Irr.twist #[actualRho, nu]
        let twistEquation ← mkEq conjugate twisted
        let packet ← withLocalDeclD `psi chiDomain fun psi => do
          let conjugatePsi ← mkAppM ``Feit.Irr.galoisConjugate #[actualHN, actualSigma, psi]
          let left ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, conjugatePsi, actualRho]
          let right ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, psi, actualRho]
          let equivalence ← mkAppM ``Iff #[left, right]
          mkForallFVars #[psi] equivalence
        let conjugateChi ← mkAppM ``Feit.Irr.galoisConjugate #[actualHN, actualSigma, actualChi]
        let selected ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, conjugateChi, actualRho]
        let lastTwo ← mkAppM ``And #[packet, selected]
        let lastThree ← mkAppM ``And #[twistEquation, lastTwo]
        let target ← mkAppM ``And #[trivial, lastThree]
        unless ← isDefEq (body.instantiate1 nu) target do
          throwError "Result changed SAME line/twist/packet/prescribed-chi semantics"
        logInfo m!"FEIT_SAME_CHARACTER_PACKET_RESULT_PASS {target}"
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) :
        MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original telescope exceeds256 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hinverts, `hInverter, `hRational, `hconjugator, `hlabel,
              `hcoeff, `hpacket, `htwist, `hcharge, `hcomponentR, `hcomponentGR,
              `hResult, `hfield, `hmatched, `allSource].contains n then
            throwError "Unexpected supplied selected outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_TELESCOPE_BINDER {n}: {t}"
            if required.contains n then logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
            let found ← visit fuel (body.instantiate1 x) (xs.push (n, x))
            return (found.1.push n, found.2)
        | .letE n t v body _ =>
          unless contexts.contains n do throwError "Unexpected original context {n}"
          logInfo m!"FEIT_TELESCOPE_LET {n}: {t} := {v}"
          withLetDecl n t v fun x => do
            let found ← visit fuel (body.instantiate1 x) (xs.push (n, x))
            return (found.1, found.2.push n)
        | .mdata _ body => visit fuel body xs
        | _ =>
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
          checkResult e xs
          return (#[], #[])
    let found ← visit 256 info.type #[]
    for n in required do
      unless (found.1.filter (· == n)).size == 1 do
        throwError "Expected exactly one original input {n}"
    for n in contexts do
      unless (found.2.filter (· == n)).size == 1 do
        throwError "Expected exactly one constructed context {n}"
    unless found.1.size == 154 && found.2.size == 6 do
      throwError "Expected154 actual domains and6 constructed contexts"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {found.1.size} domains; {required.size} names; {found.2.size} contexts"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1FullKappaPacketR67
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
      throwError "Unexpected valueless inventory declaration {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
