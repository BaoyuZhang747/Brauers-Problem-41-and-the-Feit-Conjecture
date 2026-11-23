import Feit.AxiomGate
import Feit.OddDOriginalY0CentralDiscrepancyR69

/-! Fresh full contracts for the central comparison. These explicit expected
contracts are source-backed, independent of runtime TYPE inference. All three
stored theorem TYPE/VALUEs and the unfiltered owned inventory remain checked.
Positive raw provider occurrences do not certify every application argument;
the exact source and actual output carry that additional obligation. -/
noncomputable section
open Lean Meta Elab Command
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69OddDOriginalY0CentralDiscrepancyOwnR69
universe uH uD uT

private def expectedRatio
    {G : Type uH} [Group G] (a b x : G)
    (hcentral : ∀ t : G, Commute (a * b⁻¹) t) : Prop :=
  a * x * a⁻¹ = b * x * b⁻¹

private def expectedProjection
    {H : Type uH} {D : Type uD} {Dtilde : Type uT}
    [Group H] [Group D] [Group Dtilde]
    (p : H →* D) (j : H →* Dtilde) (q : Dtilde →* D)
    (hqj : q.comp j = p)
    (hkernelCentral : ∀ v : Dtilde, q v = 1 → ∀ t : Dtilde, Commute v t)
    (u S delta : H) (hword : u * S * u⁻¹ = delta * S)
    (hTilde sTilde : Dtilde) (hqu : q hTilde = p u) (hqs : q sTilde = p S) : Prop :=
  hTilde * sTilde * hTilde⁻¹ = j delta * sTilde

private def expectedRational
    {H : Type uH} {D : Type uD} {Dtilde : Type uT}
    [Group H] [Group D] [Group Dtilde]
    (p : H →* D) (j : H →* Dtilde) (q : Dtilde →* D)
    (hqj : q.comp j = p)
    (Fdual : D →* D) (Ftilde : Dtilde →* Dtilde)
    (hfixedLift : ∀ h : D, Fdual h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ v : Dtilde, q v = 1 → ∀ t : Dtilde, Commute v t)
    (u S delta : H) (hword : u * S * u⁻¹ = delta * S)
    (hFu : Fdual (p u) = p u) (hcentral : Commute (p u) (p S))
    (sTilde : Dtilde) (hqs : q sTilde = p S) (hFs : Ftilde sTilde = sTilde) : Prop :=
  ∃ hTilde : Dtilde,
    Ftilde hTilde = hTilde ∧ q hTilde = p u ∧
    sTilde⁻¹ * hTilde * sTilde * hTilde⁻¹ = j delta ∧
    q (j delta) = 1 ∧ Ftilde (j delta) = j delta ∧
    (∀ t : Dtilde, Commute (j delta) t) ∧
    hTilde * sTilde * hTilde⁻¹ = j delta * sTilde

run_cmd do
  liftTermElabM do
    let ratio := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CentralDiscrepancyR69
      `Feit.OddDOriginalY0CentralDiscrepancyR69.conjugation_eq_of_central_ratio
    let specs : Array (Name × Name × Nat × Array (Name × Name)) := #[
      (ratio, ``expectedRatio, 6, #[(`G,`uH)]),
      (`Feit.OddDOriginalY0CentralDiscrepancyR69.conjugation_from_same_projection,
        ``expectedProjection, 19, #[(`H,`uH),(`D,`uD),(`Dtilde,`uT)]),
      (`Feit.OddDOriginalY0CentralDiscrepancyR69.rational_lift_discrepancy,
        ``expectedRational, 23, #[(`H,`uH),(`D,`uD),(`Dtilde,`uT)])]
    for (name, expectedName, arity, mapping) in specs do
      let info ← getConstInfo name
      unless info matches .thmInfo _ do throwError "Expected theorem {name}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe or partial theorem"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing stored theorem VALUE"
      let expectedInfo ← getConstInfo expectedName
      let some expectedValue := expectedInfo.value? (allowOpaque := true)
        | throwError "Missing independent expected contract"
      for expr in #[info.type,value,expectedInfo.type,expectedValue] do
        if expr.hasSorry || expr.hasSyntheticSorry || expr.hasMVar ||
            expr.hasFVar || expr.hasLooseBVars then throwError "Unclean selected/expected expression"
      unless info.levelParams.length == mapping.size &&
          expectedInfo.levelParams.length == mapping.size do
        throwError "Expected independent group universes"
      let actualLevels ← forallTelescope info.type fun xs result => do
        unless xs.size == arity do throwError "Wrong selected domain count {xs.size}/{arity}"
        let mut found : Array (Name × Name) := #[]
        for (binder, expectedLevel) in mapping do
          let mut levels : Array Name := #[]
          for x in xs do
            let localDecl ← getFVarLocalDecl x
            if localDecl.userName == binder then
              match localDecl.type with
              | .sort (.succ (.param level)) => levels := levels.push level
              | _ => throwError "Group universe domain is not a Type parameter"
          unless levels.size == 1 do throwError "Missing or duplicate group universe domain"
          unless info.levelParams.contains levels[0]! &&
              !(found.any (fun item => item.2 == levels[0]!)) do
            throwError "Noninjective actual group universe assignment"
          found := found.push (expectedLevel,levels[0]!)
        for x in xs do
          let d ← getFVarLocalDecl x
          logInfo m!"FEIT_CENTRAL_DOMAIN {name} {d.userName}: {d.type}"
        logInfo m!"FEIT_CENTRAL_RESULT {name}: {result}"
        pure found
      let mut levels : List Level := []
      for level in expectedInfo.levelParams do
        let some pair := actualLevels.find? (fun item => item.1 == level)
          | throwError "Unknown expected universe"
        levels := levels ++ [.param pair.2]
      let expectedConstant := mkConst expectedName levels
      forallTelescope (← inferType expectedConstant) fun xs _ => do
        unless xs.size == arity do throwError "Expected contract arity changed"
        let expected ← mkForallFVars xs (mkAppN expectedConstant xs)
        unless ← isDefEq info.type expected do throwError "Complete selected TYPE mismatch {name}"
        for e in #[← instantiateMVars expected, ← instantiateMVars info.type] do
          if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
            throwError "Postcomparison contract is not closed and clean"
          unless ← isProp e do throwError "Selected contract is not Prop"
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless #[``propext,``Classical.choice,``Quot.sound].contains axiomName do
          throwError "Unexpected selected axiom {axiomName}"
      logInfo m!"FEIT_CENTRAL_CONTRACT_PASS {name} domains={arity} rigidUniverses={actualLevels} tenFlagsFalse=true safe=true partial=false"
      logInfo m!"FEIT_CENTRAL_TYPE {name}: {info.type}"
      logInfo m!"FEIT_CENTRAL_BODY {name}: {value}"
      logInfo m!"FEIT_CENTRAL_AXIOMS {name}: {axioms}"

run_cmd do
  let ratio := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CentralDiscrepancyR69
    `Feit.OddDOriginalY0CentralDiscrepancyR69.conjugation_eq_of_central_ratio
  let projection := `Feit.OddDOriginalY0CentralDiscrepancyR69.conjugation_from_same_projection
  let rational := `Feit.OddDOriginalY0CentralDiscrepancyR69.rational_lift_discrepancy
  let mut total : Nat := 0
  for (owner, required) in #[(projection, #[ratio]),
      (rational, #[projection,`Feit.OddDOriginalRationalKernelLiftR57.lifted_kernel_difference])] do
    let some value := (← getConstInfo owner).value? (allowOpaque := true)
      | throwError "Missing positive-provider VALUE"
    let mut pending : List Expr := [value]
    let mut seen : Array Name := #[]
    for _ in [:65536-total] do
      if required.all seen.contains then break
      match pending with
      | [] => break
      | e :: rest =>
        pending := rest
        total := total+1
        match e with
        | .const name _ =>
          if required.contains name && !seen.contains name then seen := seen.push name
        | .app fn arg => pending := fn :: arg :: pending
        | .lam _ _ body _ => pending := body :: pending
        | .letE _ _ value body _ => pending := value :: body :: pending
        | .mdata _ body | .proj _ _ body => pending := body :: pending
        | _ => pure ()
    unless required.all seen.contains do throwError "Positive provider path not found within shared65536"
    logInfo m!"FEIT_CENTRAL_PROVIDER_PASS {owner} found={seen} totalCharges={total} sharedCap=65536 importedExpansion=false argumentIdentityNotClaimed=true"

run_cmd do
  let moduleName := `Feit.OddDOriginalY0CentralDiscrepancyR69
  let env ← getEnv
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing target module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing target data"
  for name in moduleData.constNames do
    let info ← getConstInfo name
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial inventory"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory TYPE/VALUE"
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless #[``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "Unexpected inventory axiom"
    logInfo m!"FEIT_CENTRAL_INVENTORY {name} tenFlagsFalse=true safe=true partial=false axioms={axioms}"
    logInfo m!"FEIT_CENTRAL_INVENTORY_TYPE {name}: {info.type}"
    logInfo m!"FEIT_CENTRAL_INVENTORY_BODY {name}: {value}"
  logInfo m!"FEIT_CENTRAL_UNFILTERED_INVENTORY count={moduleData.constNames.size}"

end Feit.Resume69OddDOriginalY0CentralDiscrepancyOwnR69
