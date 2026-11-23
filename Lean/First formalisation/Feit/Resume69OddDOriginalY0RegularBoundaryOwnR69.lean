import Feit.AxiomGate
import Feit.OddDOriginalY0RegularBoundaryR69

/-! Complete stored-contract audit of the actual fixed-centre boundary adapter.
Expected contracts are audit data only. Private names are resolved uniquely
inside the exact new module inventory; no generated declaration path is guessed.
Positive raw edges supplement full source and stored-body review. -/
open Lean Meta Elab Command Feit
open Feit.OddDOriginalY0NaturalCoverPairingR67
open Feit.OddDOriginalY0FixedCentreR67 Feit.OddDOriginalDiagonalQuotientR57
open Feit.OddDOriginalEquivariantSpinEmbeddingR59 Feit.CentralQuotientFixedObstruction
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
noncomputable section
namespace Feit.Resume69OddDOriginalY0RegularBoundaryOwnR69

private def expectedFixed
    {H T : Type} [Group H] [CommGroup T]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x) : Type :=
    (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus (MonoidHom.id _) ≃*
      targetFixed (diagonalKernel j) (FH.prodMap FT) hf

private def expectedSpin
    {H T : Type} [Group H] [CommGroup T]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x)
    (x : (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus (MonoidHom.id _)) : Prop :=
  let xFixed : targetFixed (diagonalKernel j) (FH.prodMap FT) hf :=
    ⟨x.val, by
      change quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf x.val = x.val
      rw [← quotient_frobenius_eq j FH FT FZ hFZ hjF hf]
      exact x.property⟩
  xFixed ∈ spinImage j FH FT hf ↔ x ∈ (rationalSpin j FH FT FZ hFZ hjF).range

private def expectedLang
    {H HStandard : Type} [Group H] [Group HStandard]
    (FH : H →* H) (phiPinned graphPinned : MulAut HStandard)
    (f : ℕ) (primalTwist : Bool) (ePin : H ≃* HStandard)
    (hPinnedF : ∀ h, ePin (FH h) =
      (phiPinned ^ f * graphPinned ^ primalTwist.toNat) (ePin h))
    (hLangPinned : ∀ h : HStandard, ∃ a : HStandard,
      (phiPinned ^ f * graphPinned ^ primalTwist.toNat) a * a⁻¹ = h) : Prop :=
    ∀ h : H, ∃ a : H, FH a * a⁻¹ = h

private def expectedMain
    {KCharge VPrimal APrimal : Type*} [Field KCharge] [AddCommGroup VPrimal]
    [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    [Ring APrimal] [Algebra KCharge APrimal]
    {G HPrimal TReg HStandard : Type} [Group G] [Group HPrimal]
    [CommGroup TReg] [Group HStandard]
    (N : Subgroup G) (rankS cParam : ℕ) (hs : 2 ≤ rankS)
    (QPrimal : QuadraticForm KCharge VPrimal)
    (BPrimal : Module.Basis
      (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VPrimal)
    (SOPrimal : Subgroup (VPrimal ≃ₗ[KCharge] VPrimal))
    (cliffPrimal : HPrimal →* APrimal)
    (primalCover : NaturalCoverInput (2 * rankS ^ 2 + cParam)
      QPrimal BPrimal SOPrimal cliffPrimal)
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
    (EPrimal : Module.Basis (Fin (2 * (2 * rankS ^ 2 + cParam))) KCharge VPrimal)
    (hPrimalUnit : ∀ i, QPrimal (EPrimal i) = 1)
    (hPrimalOrthogonal : ∀ i j, i ≠ j → QPrimal (EPrimal i + EPrimal j) = 2)
    (volumeCoeff : KChargeˣ)
    (hPrimalVolume : cliffPrimal (iN (omega : N)) =
      algebraMap KCharge APrimal (volumeCoeff : KCharge) *
        (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
    (zetaCharge : KCharge) (hZetaCharge : IsPrimitiveRoot zetaCharge 8)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (jReg : Subgroup.center HPrimal →* TReg) (FTReg : TReg →* TReg)
    (FZPrimal : Subgroup.center HPrimal →* Subgroup.center HPrimal)
    (hFZPrimal : ∀ z : Subgroup.center HPrimal,
      FPrimal (z : HPrimal) = (FZPrimal z : HPrimal))
    (hjFReg : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg (FZPrimal z))
    (phiPinned graphPinned : MulAut HStandard) (fCharge : ℕ) (primalTwist : Bool)
    (ePin : HPrimal ≃* HStandard)
    (hPinnedF : ∀ h, ePin (FPrimal h) =
      (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) (ePin h))
    (modelReg : G ≃*
      (quotientFrobenius jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).eqLocus
        (MonoidHom.id ((HPrimal × TReg) ⧸ diagonalKernel jReg)))
    (hNmodel : N = (rationalSpin jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).range.comap
      modelReg.toMonoidHom)
    (hLangTReg : ∀ t : TReg, ∃ b : TReg, FTReg b * b⁻¹ = t)
    (hLangPinned : ∀ h : HStandard, ∃ a : HStandard,
      (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) a * a⁻¹ = h) : Prop :=
    ∃ (hf : ∀ x ∈ diagonalKernel jReg, (FPrimal.prodMap FTReg) x = x)
      (eFixed : (quotientFrobenius jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).eqLocus
          (MonoidHom.id ((HPrimal × TReg) ⧸ diagonalKernel jReg)) ≃*
        targetFixed (diagonalKernel jReg) (FPrimal.prodMap FTReg) hf),
      (∀ x, (eFixed x).val = x.val) ∧
      let modelFixed := modelReg.trans eFixed
      let T0 := (torusImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom
      let q := (boundary jReg FPrimal FTReg hf).comp modelFixed.toMonoidHom
      N = (spinImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom ∧
      Function.Surjective q ∧ q.ker = N ⊔ T0 ∧ T0 ≤ Subgroup.center G ∧
      Nat.card (diagonalKernel jReg) = 4

feit_assert_module_axioms Feit.OddDOriginalY0RegularBoundaryR69
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0RegularBoundaryR69.original_y0_regular_boundary

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0RegularBoundaryR69
    let env ← getEnv
    let some moduleIndex := env.getModuleIdx? ns | throwError "Missing exact boundary module"
    let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
    let resolveLocal (tail : String) : MetaM Name := do
      let names := data.constNames.filter fun n => n.toString.endsWith ("." ++ tail)
      unless names.size == 1 do throwError "Nonunique selected authored declaration {tail}: {names}"
      return names[0]!
    let rec contractType (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => throwError "Expected contract telescope exceeded128"
      | fuel+1 =>
        match e with
        | .lam n ty body bi => return .forallE n ty (← contractType fuel body) bi
        | .mdata _ body => contractType fuel body
        | _ => return e
    for (shortName, expectedName, expectedCount, expectedLevels) in #[
        ("fixedModelEquiv", ``expectedFixed, 11, 0),
        ("spin_image_transport", ``expectedSpin, 12, 0),
        ("pinned_lang_transport", ``expectedLang, 13, 0),
        ("original_y0_regular_boundary", ``expectedMain, 59, 3)] do
      let declaration ← resolveLocal shortName
      if shortName == "original_y0_regular_boundary" then
        unless declaration == ns ++ `original_y0_regular_boundary do throwError "Unexpected public name"
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected stored value"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
          !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar do throwError "Selected placeholder/free variable"
      let expected ← getConstInfo expectedName
      let some expectedValue := expected.value? (allowOpaque := true) | throwError "Missing expected contract"
      unless info.levelParams.length == expectedLevels && expected.levelParams.length == expectedLevels do
        throwError "Unexpected actual/expected universe count {declaration}"
      let levels := info.levelParams.map Level.param
      let expectedType ← contractType 128
        (expectedValue.instantiateLevelParams expected.levelParams levels)
      unless !expectedType.hasSorry && !expectedType.hasSyntheticSorry &&
          !expectedType.hasMVar && !expectedType.hasFVar do throwError "Unclosed expected TYPE"
      unless ← isDefEq info.type expectedType do throwError "Complete actual TYPE differs {declaration}"
      logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
      logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
      logInfo m!"FEIT_SELECTED_LEVELS {declaration}: {info.levelParams}"
      logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"
      forallTelescope info.type fun xs result => do
        unless xs.size == expectedCount do throwError "Unexpected binder count {declaration}: {xs.size}"
        for x in xs do
          let domain ← inferType x
          logInfo m!"FEIT_DOMAIN {declaration}: {x}: {domain}"
          if ← isProp domain then
            if ← isDefEq domain result then throwError "Direct result domain {declaration}: {x}"
        logInfo m!"FEIT_RESULT {declaration}: {result}"
        logInfo m!"FEIT_COMPLETE_TYPE_PASS {declaration}: binders={xs.size}"

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0RegularBoundaryR69
    let env ← getEnv
    let some moduleIndex := env.getModuleIdx? ns | throwError "Missing provider module"
    let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing provider data"
    let resolveLocal (tail : String) : MetaM Name := do
      let names := data.constNames.filter fun n => n.toString.endsWith ("." ++ tail)
      unless names.size == 1 do throwError "Nonunique authored provider {tail}"
      return names[0]!
    let fixedName ← resolveLocal "fixedModelEquiv"
    let spinName ← resolveLocal "spin_image_transport"
    let langName ← resolveLocal "pinned_lang_transport"
    -- Only the eight generated theorem names observed in this exact failed audit.
    -- All root/helper Expr pops share one65536 budget; no imported VALUE is opened.
    let checkFixedOwnedPath : MetaM Unit := do
      let allowed : Array Name := #[
        fixedName ++ `_proof_1, fixedName ++ `_proof_2,
        fixedName ++ `_proof_3, fixedName ++ `_proof_4,
        fixedName ++ `_proof_5, fixedName ++ `_proof_6,
        fixedName ++ `_proof_7, fixedName ++ `_proof_8]
      for name in allowed do
        unless data.constNames.contains name do
          throwError "Observed generated helper missing from SAME module {name}"
      let provider := `Feit.OddDOriginalY0FixedCentreR67.quotient_frobenius_eq
      let rootInfo ← getConstInfo fixedName
      let some rootValue := rootInfo.value? (allowOpaque := true)
        | throwError "Missing exact fixed-equivalence root VALUE"
      let mut pending : Array (Expr × Array Name) := #[(rootValue, #[fixedName])]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut visited : Array Name := #[]
      let mut popped : Nat := 0
      let mut found := false
      while !pending.isEmpty && !found && popped < 65536 do
        let (e, path) := pending.back!
        pending := pending.pop
        popped := popped + 1
        let key : ExprStructEq := ⟨e⟩
        if seen.contains key then continue
        seen := seen.insert key
        match e with
        | .const name _ =>
          if name == provider then
            unless path.size > 1 do
              throwError "Expected observed generated-helper path, got direct root edge"
            found := true
            logInfo m!"FEIT_OWNED_PROVIDER_PATH {provider}: path={path.push name}"
          else if allowed.contains name && !visited.contains name then
            unless data.constNames.contains name do throwError "Helper owner mismatch {name}"
            if visited.size >= 8 || path.size >= 9 then
              throwError "Exact owned helper traversal exceeded eight helpers/depth eight"
            visited := visited.push name
            let helperInfo ← getConstInfo name
            match helperInfo with
            | .thmInfo _ => pure ()
            | _ => throwError "Observed generated helper is not a theorem {name}"
            let some helperValue := helperInfo.value? (allowOpaque := true)
              | throwError "Missing generated theorem VALUE {name}"
            unless ← isProp helperInfo.type do throwError "Generated helper TYPE is not Prop {name}"
            unless !helperInfo.type.hasSorry && !helperInfo.type.hasSyntheticSorry &&
                !helperInfo.type.hasMVar && !helperInfo.type.hasFVar &&
                !helperInfo.type.hasLooseBVars && !helperValue.hasSorry &&
                !helperValue.hasSyntheticSorry && !helperValue.hasMVar &&
                !helperValue.hasFVar && !helperValue.hasLooseBVars do
              throwError "Generated helper TYPE/VALUE is not closed and clean {name}"
            logInfo m!"FEIT_OWNED_PROOF_FLAGS {name}: kind=theorem prop=true typeSorry={helperInfo.type.hasSorry} typeSynthetic={helperInfo.type.hasSyntheticSorry} typeMVar={helperInfo.type.hasMVar} typeFVar={helperInfo.type.hasFVar} typeLoose={helperInfo.type.hasLooseBVars} valueSorry={helperValue.hasSorry} valueSynthetic={helperValue.hasSyntheticSorry} valueMVar={helperValue.hasMVar} valueFVar={helperValue.hasFVar} valueLoose={helperValue.hasLooseBVars}"
            withOptions (fun options => options.setBool `pp.proofs true) do
              logInfo m!"FEIT_OWNED_PROOF_TYPE {name}: {helperInfo.type}"
              logInfo m!"FEIT_OWNED_PROOF_VALUE {name}: {helperValue}"
            logInfo m!"FEIT_OWNED_PROOF_REACHABLE {name}: path={path.push name}"
            pending := pending.push (helperValue, path.push name)
        | .app f a => pending := pending.push (a, path) |>.push (f, path)
        | .lam _ ty body _ | .forallE _ ty body _ =>
          pending := pending.push (ty, path) |>.push (body, path)
        | .letE _ ty val body _ =>
          pending := pending.push (ty, path) |>.push (val, path) |>.push (body, path)
        | .mdata _ body | .proj _ _ body => pending := pending.push (body, path)
        | _ => pure ()
      unless found do
        throwError "Required owned provider path absent-or-cut {fixedName}->{provider}; popped={popped}; pending={pending.size}; visitedExprs={seen.size}; helpers={visited}"
      logInfo m!"FEIT_OWNED_PROVIDER_PATH_PASS {fixedName}: provider={provider}; popped={popped}; pending={pending.size}; visitedExprs={seen.size}; helpers={visited}; sharedRawPopCap=65536"
    checkFixedOwnedPath
    let pairs := #[(ns ++ `original_y0_regular_boundary,
        #[`Feit.OddDOriginalY0FixedCentreR67.original_four_centre_words,
          `Feit.OddDOriginalY0FixedCentreR67.original_fixed_centre,
          `Feit.OddDOriginalDiagonalAmbientR57.original_ambient_data,
          fixedName, spinName, langName])]
    for (target, required) in pairs do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing raw provider root"
      let mut pending := #[value]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut popped : Nat := 0
      while !pending.isEmpty && found.size < required.size && popped < 65536 do
        let e := pending.back!
        pending := pending.pop
        popped := popped + 1
        let key : ExprStructEq := ⟨e⟩
        if seen.contains key then continue
        seen := seen.insert key
        match e with
        | .const n _ => if required.contains n && !found.contains n then found := found.push n
        | .app f a => pending := pending.push a |>.push f
        | .lam _ ty body _ | .forallE _ ty body _ => pending := pending.push ty |>.push body
        | .letE _ ty val body _ => pending := pending.push ty |>.push val |>.push body
        | .mdata _ body | .proj _ _ body => pending := pending.push body
        | _ => pure ()
      for n in required do
        unless found.contains n do
          throwError "Required raw edge absent-or-cut {target}->{n}; popped={popped}; pending={pending.size}; visited={seen.size}"
      logInfo m!"FEIT_PROVIDER_EDGES {target}: {found}; popped={popped}; visited={seen.size}"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.OddDOriginalY0RegularBoundaryR69
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing inventory module"
  let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing inventory data"
  let mut count : Nat := 0
  for declaration in data.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE placeholder/free variable {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module VALUE placeholder/free variable {declaration}"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Mandatory stored VALUE missing {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    count := count+1
  logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName} count={count}"

end Feit.Resume69OddDOriginalY0RegularBoundaryOwnR69
