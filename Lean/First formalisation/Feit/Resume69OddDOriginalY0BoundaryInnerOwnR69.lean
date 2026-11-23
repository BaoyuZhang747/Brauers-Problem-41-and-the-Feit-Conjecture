import Feit.AxiomGate
import Feit.OddDOriginalY0BoundaryInnerR69

/-! Fresh whole-contract audit of the SAME original boundary and its local
kernel-to-inner consequence. No field/packet membership is inferred. -/
noncomputable section
set_option Elab.async false
open Lean Elab Command Meta
namespace Feit.Resume69OddDOriginalY0BoundaryInnerOwnR69
open OddDOriginalY0NaturalCoverPairingR67 OddDOriginalDiagonalQuotientR57
open OddDOriginalEquivariantSpinEmbeddingR59 CentralQuotientFixedObstruction

private def expectedMain : Prop :=
  ∀ {KCharge VPrimal APrimal : Type*} [Field KCharge] [AddCommGroup VPrimal]
    [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    [Ring APrimal] [Algebra KCharge APrimal]
    {G HPrimal TReg HStandard : Type} [Group G] [Group HPrimal]
    [CommGroup TReg] [Group HStandard]
    (N : Subgroup G) [N.Normal] (rankS cParam : ℕ) (hs : 2 ≤ rankS)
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
      (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) a * a⁻¹ = h),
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
      Nat.card (diagonalKernel jReg) = 4 ∧
      (∀ a : G, q a = 1 → ∃ n : N,
        (MulAut.conjNormal a : MulAut N) = MulAut.conj n)

run_cmd do
  liftTermElabM do
    let target := ``OddDOriginalY0BoundaryInnerR69.original_y0_boundary_kernel_inner
    let info ← getConstInfo target
    let .thmInfo actual ← pure info | throwError "Selected result is not a theorem"
    let expectedInfo ← getConstInfo ``expectedMain
    let .defnInfo expectedDef ← pure expectedInfo | throwError "Missing complete expected contract"
    unless info.levelParams.length == 3 && expectedInfo.levelParams.length == 3 do
      throwError "Expected exactly three original field/vector/algebra universes"
    if info.isUnsafe || info.isPartial || expectedInfo.isUnsafe || expectedInfo.isPartial then
      throwError "Unsafe or partial declaration/expected contract"
    let expected := expectedDef.value.instantiateLevelParams expectedInfo.levelParams
      (info.levelParams.map Level.param)
    for e in #[actual.type, actual.value, expected] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean whole selected TYPE/VALUE/expected contract"
      Meta.check e
    unless ← isDefEq actual.type expected do
      throwError "Whole SAME boundary plus inner consequence differs from expected contract"
    unless ← isDefEq (← inferType actual.value) actual.type do
      throwError "Stored VALUE has wrong complete TYPE"
    for e in #[(← instantiateMVars actual.type), (← instantiateMVars actual.value),
        (← instantiateMVars expected)] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean post-comparison whole expressions"
    logInfo m!"FEIT_STRUCTURAL {target} typeSorry={actual.type.hasSorry} typeSynthetic={actual.type.hasSyntheticSorry} typeMVar={actual.type.hasMVar} typeFVar={actual.type.hasFVar} typeLoose={actual.type.hasLooseBVars} valueSorry={actual.value.hasSorry} valueSynthetic={actual.value.hasSyntheticSorry} valueMVar={actual.value.hasMVar} valueFVar={actual.value.hasFVar} valueLoose={actual.value.hasLooseBVars}"
    logInfo m!"FEIT_KIND_SAFETY {target} theorem unsafe={info.isUnsafe} partial={info.isPartial}"
    logInfo m!"FEIT_SELECTED_LEVELS {target}: {info.levelParams}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {target}: {← Lean.collectAxioms target}"
    logInfo m!"FEIT_SELECTED_TYPE {target}: {actual.type}"
    logInfo m!"FEIT_SELECTED_BODY {target}: {actual.value}"
    logInfo m!"FEIT_EXPECTED_TYPE {target}: {expected}"
    forallTelescope actual.type fun xs result => do
      unless xs.size == 60 do throwError "Expected all60 original domains including normality"
      let mut instances : Nat := 0
      for x in xs do
        let decl ← getFVarLocalDecl x
        if decl.binderInfo == .instImplicit then instances := instances+1
        logInfo m!"FEIT_DOMAIN {target}: {decl.userName}: {decl.type}"
        if ← isProp decl.type then
          if ← isDefEq decl.type result then throwError "Direct result as an input"
      unless instances == 11 do throwError "Expected11 instances and49 ordinary original names"
      logInfo m!"FEIT_RESULT {target}: {result}"
      logInfo m!"FEIT_COMPLETE_TYPE_PASS {target}: domains={xs.size}; instances={instances}; ordinary={xs.size-instances}"
    let provider := ``OddDOriginalY0RegularBoundaryR69.original_y0_regular_boundary
    let mut pending := #[actual.value]
    let mut seen : Std.HashSet ExprStructEq := {}
    let mut popped : Nat := 0
    let mut found := false
    while !pending.isEmpty && !found && popped < 65536 do
      let e := pending.back!
      pending := pending.pop
      popped := popped+1
      let key : ExprStructEq := ⟨e⟩
      if seen.contains key then continue
      seen := seen.insert key
      match e with
      | .const n _ => if n == provider then found := true
      | .app f a => pending := pending.push a |>.push f
      | .lam _ ty body _ | .forallE _ ty body _ => pending := pending.push ty |>.push body
      | .letE _ ty val body _ => pending := pending.push ty |>.push val |>.push body
      | .mdata _ body | .proj _ _ body => pending := pending.push body
      | _ => pure ()
    unless found do
      throwError "Exact boundary provider absent-or-cut: popped={popped}; pending={pending.size}"
    logInfo m!"FEIT_PROVIDER_PASS {target}: {provider}; popped={popped}; pending={pending.size}; visited={seen.size}; cap=65536"

end Feit.Resume69OddDOriginalY0BoundaryInnerOwnR69

feit_assert_module_axioms Feit.OddDOriginalY0BoundaryInnerR69

open Lean Elab Command Meta in
run_cmd do
  let moduleName := `Feit.OddDOriginalY0BoundaryInnerR69
  let env ← getEnv
  let some idx := env.getModuleIdx? moduleName | throwError "Missing mathematical module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data"
  for declaration in data.constNames do
    let info ← getConstInfo declaration
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial stored declaration"
    let some value := info.value? (allowOpaque := true)
      | throwError "Mandatory stored VALUE missing"
    let kind ← match info with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | _ => throwError "Unexpected declaration kind in theorem-only source"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean module TYPE or VALUE"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    logInfo m!"FEIT_INVENTORY_FLAGS {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName}: {data.constNames.size}"
