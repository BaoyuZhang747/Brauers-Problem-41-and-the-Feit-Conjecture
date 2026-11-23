import Feit.AxiomGate
import Feit.OddDOriginalY0RegularLiftDiscrepanciesR69

/-! Full source-backed original caller contract, independently explicit from
runtime TYPE inference. Six semantic type universes are aligned rigidly.
All original inputs, eight defined objects and both exact discrepancy clauses
are compared. Positive provider occurrences are provenance only; they do not
automatically compare every application argument. Exact source/BODY review
retains that obligation and the actual dual-model applicability boundary. -/
noncomputable section
open Lean Meta Elab Command
open Module
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69OddDOriginalY0RegularLiftDiscrepanciesOwnR69
open OddDOriginalY0DualComponentWordsR69
universe uK uV uC uH uD uT

private def expected : Prop :=
  ∀
    {K : Type uK} {V : Type uV} {C : Type uC} {H : Type uH} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (B : Basis (Index s c) K V)
    (Q : QuadraticForm K V) (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    (cliff : H →* C) (hCliff : Function.Injective cliff)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1)
    (natural : H →* SO) (hOnto : Function.Surjective natural)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (z omega : Subgroup.center H) (hScalar : cliff (z : H) = -1)
    (bPrime Tminus Tplus : H) (R : Fin c → H)
    (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)
    (hPrime : cliff bPrime = iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => iota (B (.inr (j, true))))).prod)
    (hMinus : cliff Tminus = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hPlus : cliff Tplus = (List.ofFn (fun i => iota (B (.inl (i, false))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (hVolume : cliff (omega : H) = cliff Tplus * cliff Tminus *
      (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod)
    (b : H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true))))
    (p f : ℕ) [ExpChar K p] (hq : Odd (p ^ f))
    (σ : K →+* K) (hσ : ∀ u, σ u = u ^ (p ^ f))
    (σV : V →ₛₗ[σ] V) (hσB : ∀ i, σV (B i) = B i)
    (FqNat : SO →* SO)
    (hFqNat : ∀ t : SO, ∀ v : V,
      (FqNat t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (tNat : SO)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, true))) = B (.inr (j, false)))
    {D : Type uD} [Group D] (pi : SO →* D)
    (hPiMinus : ∀ z : SO, (∀ v : V, (z : V ≃ₗ[K] V) v = -v) → pi z = 1)
    (x : ℕ),
    let W : SO := blockSwap B Q hQ SO hSO
    let kNat : SO := natural b
    let gNat : SO := natural bPrime * W
    let S : H := Tminus * (List.ofFn R).prod
    let r : ℕ := ((p ^ f - 1) / 2) % 2
    let F0Nat : SO →* SO := (MulAut.conj kNat ^ (s ^ 2 * r)).toMonoidHom.comp FqNat
    let FNat : SO →* SO := (MulAut.conj kNat ^ x).toMonoidHom.comp F0Nat
    let sDual : D := pi tNat
    ∀ (Fdual : D →* D) (hFDual : ∀ t : SO, pi (FNat t) = Fdual (pi t)),
    ∀ {Dtilde : Type uT} [Group Dtilde]
      (jSpin : H →* Dtilde) (qDual : Dtilde →* D) (Ftilde : Dtilde →* Dtilde)
      (hqj : qDual.comp jSpin = pi.comp natural)
      (hfixedLift : ∀ h : D, Fdual h = h →
        ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ qDual hTilde = h)
      (hkernelCentral : ∀ v : Dtilde, qDual v = 1 → ∀ t : Dtilde, Commute v t)
      (sTilde : Dtilde) (hqsTilde : qDual sTilde = pi tNat)
      (hFsTilde : Ftilde sTilde = sTilde),
    ∃ gSpin : H, natural gSpin = gNat ∧
      gSpin * Tminus * gSpin⁻¹ = (z : H) ^ c * Tplus ∧
      cliff (gSpin * (List.ofFn R).prod * gSpin⁻¹) =
        algebraMap K C ((-1 : K) ^ c) *
          (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod *
          cliff (List.ofFn R).prod ∧
      gSpin * S * gSpin⁻¹ = (z : H) ^ (s ^ 2) * (omega : H) * S ∧
      natural S = tNat ∧ (pi.comp natural) S = sDual ∧
      kNat ^ 2 = 1 ∧ Commute kNat gNat ∧ gNat ^ 2 = kNat ^ c ∧
      FNat kNat = kNat ∧ FNat gNat = gNat ∧
      Commute (pi kNat) sDual ∧ Commute (pi gNat) sDual ∧
      Fdual (pi kNat) = pi kNat ∧ Fdual (pi gNat) = pi gNat ∧
      ∃ kTilde gTilde : Dtilde,
        Ftilde kTilde = kTilde ∧ qDual kTilde = pi kNat ∧
        sTilde⁻¹ * kTilde * sTilde * kTilde⁻¹ = jSpin (z : H) ∧
        qDual (jSpin (z : H)) = 1 ∧ Ftilde (jSpin (z : H)) = jSpin (z : H) ∧
        (∀ t : Dtilde, Commute (jSpin (z : H)) t) ∧
        kTilde * sTilde * kTilde⁻¹ = jSpin (z : H) * sTilde ∧
        Ftilde gTilde = gTilde ∧ qDual gTilde = pi gNat ∧
        sTilde⁻¹ * gTilde * sTilde * gTilde⁻¹ = jSpin ((z : H) ^ (s ^ 2) * (omega : H)) ∧
        qDual (jSpin ((z : H) ^ (s ^ 2) * (omega : H))) = 1 ∧
        Ftilde (jSpin ((z : H) ^ (s ^ 2) * (omega : H))) =
          jSpin ((z : H) ^ (s ^ 2) * (omega : H)) ∧
        (∀ t : Dtilde, Commute (jSpin ((z : H) ^ (s ^ 2) * (omega : H))) t) ∧
        gTilde * sTilde * gTilde⁻¹ =
          jSpin ((z : H) ^ (s ^ 2) * (omega : H)) * sTilde

run_cmd do
  liftTermElabM do
    let name := `Feit.OddDOriginalY0RegularLiftDiscrepanciesR69.original_y0_regular_lift_discrepancies
    let info ← getConstInfo name
    unless info matches .thmInfo _ do throwError "Original caller must be a theorem"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial original caller"
    let some value := info.value? (allowOpaque := true) | throwError "Missing original caller VALUE"
    let expectedInfo ← getConstInfo ``expected
    let some expectedValue := expectedInfo.value? (allowOpaque := true) | throwError "Missing explicit contract"
    for e in #[info.type,value,expectedInfo.type,expectedValue] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean actual/expected contract"
    let mapping : Array (Name × Name) := #[(`K,`uK),(`V,`uV),(`C,`uC),(`H,`uH),(`D,`uD),(`Dtilde,`uT)]
    unless info.levelParams.length == 6 && expectedInfo.levelParams.length == 6 do
      throwError "Expected six independent original type universes"
    let mut current := info.type
    let mut actualLevels : Array (Name × Name) := #[]
    let mut domains : Nat := 0
    let mut lets : Array Name := #[]
    for _ in [:160] do
      match current with
      | .forallE binder domain body _ =>
        domains := domains+1
        if let some entry := mapping.find? (fun item => item.1 == binder) then
          let .sort (.succ (.param level)) := domain
            | throwError "Original type universe binder shape changed"
          unless info.levelParams.contains level &&
              !(actualLevels.any (fun item => item.1 == entry.2 || item.2 == level)) do
            throwError "Nonbijective original universe assignment"
          actualLevels := actualLevels.push (entry.2,level)
        current := body
      | .letE binder _ _ body _ =>
        lets := lets.push binder
        current := body
      | .mdata _ body => current := body
      | _ => break
    unless actualLevels.size == 6 && lets == #[`W,`kNat,`gNat,`S,`r,`F0Nat,`FNat,`sDual] do
      throwError "Original semantic universes/eight defined objects changed"
    unless current.isAppOfArity ``Exists 2 do throwError "Original result must expose the SAME gSpin"
    let mut levelArgs : List Level := []
    for level in expectedInfo.levelParams do
      let some item := actualLevels.find? (fun item => item.1 == level)
        | throwError "Unknown expected universe"
      levelArgs := levelArgs ++ [.param item.2]
    let expectedConstant := mkConst ``expected levelArgs
    unless ← isDefEq info.type expectedConstant do throwError "Full original caller contract differs"
    for e in #[← instantiateMVars info.type, ← instantiateMVars expectedConstant] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclosed postcomparison TYPE"
      unless ← isProp e do throwError "Original contract not Prop"
    let rec display (fuel : Nat) (e : Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Original telescope display bound exceeded"
      | fuel+1 =>
        match e with
        | .forallE binder domain body bi =>
          logInfo m!"FEIT_REGULAR_DOMAIN {binder}: {domain}"
          withLocalDecl binder bi domain fun x => display fuel (body.instantiate1 x)
        | .letE binder domain val body _ =>
          logInfo m!"FEIT_REGULAR_CONTEXT {binder}: {domain} := {val}"
          withLetDecl binder domain val fun x => display fuel (body.instantiate1 x)
        | .mdata _ body => display fuel body
        | _ => logInfo m!"FEIT_REGULAR_RESULT {e}"
    display 160 info.type
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless #[``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "Unexpected original caller axiom"
    logInfo m!"FEIT_REGULAR_CONTRACT_PASS domains={domains} lets={lets.size} rigidUniverses={actualLevels} tenFlagsFalse=true safe=true partial=false"
    logInfo m!"FEIT_REGULAR_TYPE {info.type}"
    logInfo m!"FEIT_REGULAR_BODY {value}"
    logInfo m!"FEIT_REGULAR_AXIOMS {axioms}"

run_cmd do
  let name := `Feit.OddDOriginalY0RegularLiftDiscrepanciesR69.original_y0_regular_lift_discrepancies
  let required : Array Name := #[
    `Feit.OddDOriginalY0RationalComponentRepresentativesR69.original_y0_rational_component_representatives,
    `Feit.OddDOriginalY0KSpinWordR69.original_two_letter_spin_discrepancy,
    `Feit.OddDOriginalY0CentralDiscrepancyR69.rational_lift_discrepancy]
  let some value := (← getConstInfo name).value? (allowOpaque := true)
    | throwError "Missing caller positive-provider VALUE"
  -- Positive provenance is restricted to the three actually printed proof paths.
  -- No imported VALUE, motive, annotation, unselected let or later continuation is traversed.
  let splitApp (e : Expr) (budget : Nat) : CommandElabM (Expr × Array Expr × Nat) := do
    let mut head := e
    let mut reverseArgs : Array Expr := #[]
    let mut used : Nat := 0
    for _ in [:min 128 budget] do
      used := used+1
      match head with
      | .app fn arg => reverseArgs := reverseArgs.push arg; head := fn
      | .mdata _ body => head := body
      | _ => return (head,reverseArgs.reverse,used)
    throwError "Selected application exceeds existing shared budget or128 spine bound"
  let sameName (arg : Expr) (context : Array Name) (binder : Name) : CommandElabM Unit := do
    let .bvar index := arg | throwError "Selected argument must be an exact raw original/local binder: {binder}"
    unless index < context.size && context[context.size-1-index]! == binder &&
        (context.filter (fun n => n == binder)).size == 1 do
      throwError "Selected argument has changed binder identity: {binder}"
  let mut current := value
  let mut context : Array Name := #[]
  let mut lambdaCount : Nat := 0
  let mut prefixLets : Array Name := #[]
  let mut proofLets : Array Name := #[]
  let mut andCount : Nat := 0
  let mut stage : Nat := 0
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  let mut complete := false
  for _ in [:65536] do
    if count >= 65536 then throwError "Selected paths exhausted shared65536 budget"
    count := count+1
    if context.size > 160 then throwError "Selected raw binder context exceeds160"
    match current with
    | .lam binder _ body _ =>
      lambdaCount := lambdaCount+1
      context := context.push binder
      current := body
    | .letE binder _ letValue body _ =>
      if stage == 0 then
        let expectedLets : Array Name := #[`W,`kNat,`gNat,`S,`r,`F0Nat,`FNat,`sDual]
        unless prefixLets.size < expectedLets.size && expectedLets[prefixLets.size]! == binder do
          throwError "Original eight-let prefix changed"
        prefixLets := prefixLets.push binder
      else
        let expectedLets : Array Name := #[`hkWord,`hqsSpin,`hKcentral,`hGcentral,`hGfixed]
        unless andCount == 14 && proofLets.size < expectedLets.size && expectedLets[proofLets.size]! == binder do
          throwError "Observed original proof-let sequence changed"
        if binder == `hkWord then
          let mut word := letValue
          for _ in [:2] do
            let (head,args,used) ← splitApp word (65536-count)
            count := count+used
            if let .proj structName fieldIndex proof := head then
              unless structName == ``And && fieldIndex == 1 && args.isEmpty do
                throwError "Expected literal And.right projection"
              word := proof
            else
              unless head.isConstOf ``And.right && args.size == 3 do
                throwError "Expected literal And.right3 application"
              word := args[2]!
          let (head,args,used) ← splitApp word (65536-count)
          count := count+used
          unless head.isConstOf required[1]! && args.size == 32 do
            throwError "Expected exact KWORD32 after two right projections"
          for i in [:10] do
            unless args[i]! == mkBVar (context.size-1-i) do
              throwError "KWORD original type/instance argument changed at{i}"
          let names : Array Name := #[`s,`c,`first,`B,`iota,`cliff,`hCliff,`SO,`natural,
            `hNatural,`reflection,`hReflection,`hEvenWord,`z,`hScalar,`Tminus,`R,
            `zeta,`hMinus,`hR,`b,`hB]
          for i in [:names.size] do sameName args[10+i]! context names[i]!
          seen := seen.push required[1]!
          logInfo m!"FEIT_REGULAR_PATH_PROVIDER KWORD arity=32 exactArguments=32 charges={count}"
        proofLets := proofLets.push binder
      context := context.push binder
      current := body
    | .mdata _ body => current := body
    | _ =>
      let (head,args,used) ← splitApp current (65536-count)
      count := count+used
      if stage == 0 then
        unless lambdaCount == 79 && prefixLets.size == 8 && context.size == 87 &&
            head.isConstOf ``Exists.casesOn && args.size == 5 do
          throwError "Expected original79/eight-let prefix then Exists.casesOn5"
        let (provider,actual,used) ← splitApp args[3]! (65536-count)
        count := count+used
        unless provider.isConstOf required[0]! && actual.size == 68 do
          throwError "Expected literal original rational68 major premise"
        for i in [:66] do
          unless actual[i]! == mkBVar (context.size-1-i) do
            throwError "Rational original argument changed at{i}"
        for i in [:2] do
          unless actual[66+i]! == mkBVar (context.size-1-(74+i)) do
            throwError "Rational SAME Fdual/hFDual argument changed"
        seen := seen.push required[0]!
        logInfo m!"FEIT_REGULAR_PATH_PROVIDER RATIONAL arity=68 exactArguments=68 charges={count}"
        stage := 1
        current := args[4]!
      else if head.isConstOf ``And.casesOn then
        unless args.size == 5 && andCount < 14 && proofLets.isEmpty do
          throwError "Expected only the fourteen observed And.casesOn5 continuations"
        andCount := andCount+1
        current := args[4]!
      else
        unless head.isConstOf ``Exists.casesOn && args.size == 5 &&
            andCount == 14 && proofLets.size == 5 && seen.size == 2 do
          throwError "Expected first central-lift Exists.casesOn5 after selected proof lets"
        let (provider,actual,used) ← splitApp args[3]! (65536-count)
        count := count+used
        unless provider.isConstOf required[2]! && actual.size == 23 do
          throwError "Expected exact first central rational-lift23 major premise"
        let selected : Array (Nat × Name) := #[(0,`H),(1,`D),(2,`Dtilde),(7,`jSpin),
          (8,`qDual),(9,`hqj),(10,`Fdual),(11,`Ftilde),(12,`hfixedLift),
          (13,`hkernelCentral),(14,`b),(15,`S),(17,`hkWord),(18,`hFDk),
          (19,`hKcentral),(20,`sTilde),(21,`hqsSpin),(22,`hFsTilde)]
        for item in selected do sameName actual[item.1]! context item.2
        seen := seen.push required[2]!
        logInfo m!"FEIT_REGULAR_PATH_PROVIDER CENTRAL_FIRST arity=23 selectedExactArguments=18 charges={count}"
        complete := true
        break
  unless complete && required.all seen.contains && count <= 65536 do
    throwError "All three original providers must pass on their selected paths"
  logInfo m!"FEIT_REGULAR_PROVIDER_PASS found={seen} charges={count} cap=65536 importedExpansion=false wholeGraphCompleteness=false rationalExact68=true wordExact32=true centralSelected18of23=true secondCentralApplicationNotScanned=true"

run_cmd do
  let moduleName := `Feit.OddDOriginalY0RegularLiftDiscrepanciesR69
  let env ← getEnv
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing original module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing original module data"
  for name in moduleData.constNames do
    let info ← getConstInfo name
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inventory"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory TYPE/VALUE"
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless #[``propext,``Classical.choice,``Quot.sound].contains axiomName do
        throwError "Unexpected inventory axiom"
    logInfo m!"FEIT_REGULAR_INVENTORY {name} tenFlagsFalse=true safe=true partial=false axioms={axioms}"
    logInfo m!"FEIT_REGULAR_INVENTORY_TYPE {name}: {info.type}"
    logInfo m!"FEIT_REGULAR_INVENTORY_BODY {name}: {value}"
  logInfo m!"FEIT_REGULAR_UNFILTERED_INVENTORY count={moduleData.constNames.size}"

end Feit.Resume69OddDOriginalY0RegularLiftDiscrepanciesOwnR69
