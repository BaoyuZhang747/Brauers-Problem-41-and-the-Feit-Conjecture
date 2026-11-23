import Feit.AxiomGate
import Feit.SpecialLinearWeightedGroupBaseChangeR69

/-! Independent complete weighted Hopf and actual categorical group contracts.
All stored values are checked; selected proof displays remain bounded. -/
noncomputable section
open Lean Meta Elab Command
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Feit SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerHopfR6
open ScalarExtensionBialgebraMapR7 Bialgebra
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Resume69WeightedGroupAudit

attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing

section ExpectedExpressions
set_option backward.isDefEq.respectTransparency false

def expectedClosedComul :=
  ∀ (K J : Type) [CommRing K] [Fintype J] [DecidableEq J] (v : J → ℤ),
    let R := SpecialRing K J v
    toSpecial K J v (comulAlgHom K R) =
      toSpecial K J v (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] R) *
        toSpecial K J v (Algebra.TensorProduct.includeRight : R →ₐ[K] R ⊗[K] R)

def expectedClosedComulComp :=
  ∀ (K J : Type) [CommRing K] [Fintype J] [DecidableEq J] (v : J → ℤ)
    (A : Type) [CommRing A] [Algebra K A],
    let R := SpecialRing K J v
    ∀ (p : R ⊗[K] R →ₐ[K] A),
      toSpecial K J v (p.comp (comulAlgHom K R)) =
        toSpecial K J v (p.comp (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] R)) *
          toSpecial K J v (p.comp (Algebra.TensorProduct.includeRight : R →ₐ[K] R ⊗[K] R))

def expectedCounit :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    let R := SpecialRing F I w
    let S := SpecialRing L I w
    let E := SpecialLinearWeightedBaseChangeR69.equiv I F L w
    restriction F L R L ((counitAlgHom L S).comp E.toAlgHom) =
      (Algebra.ofId F L).comp (counitAlgHom F R)

def expectedComul :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    let R := SpecialRing F I w
    let S := SpecialRing L I w
    let E := SpecialLinearWeightedBaseChangeR69.equiv I F L w
    restriction F L R (S ⊗[L] S) ((comulAlgHom L S).comp E.toAlgHom) =
      (pair F L R S (restriction F L R S E.toAlgHom)).comp (comulAlgHom F R)

def expectedEquiv :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    L ⊗[F] SpecialRing F I w ≃ₐc[L] SpecialRing L I w

def expectedEquivUnderlying :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    (SpecialLinearWeightedGroupBaseChangeR69.equiv I F L w).toAlgEquiv =
      SpecialLinearWeightedBaseChangeR69.equiv I F L w

def expectedPullback :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    Grp (Over (Spec (CommRingCat.of L)))

def expectedGroupIso :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    SpecialLinearWeightedGroupBaseChangeR69.pullbackGroup I F L w ≅
      SpecialLinearCentralizerSchemeR6.specialGroup L I w

def expectedGroupUnderlying :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    let R := SpecialRing F I w
    let S := SpecialRing L I w
    let E := SpecialLinearWeightedBaseChangeR69.equiv I F L w
    (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom.hom.hom.left =
      (pullbackSymmetry ..).hom ≫ (pullbackSpecIso F L R).hom ≫
        Spec.map (CommRingCat.ofHom E.symm.toRingHom)

def expectedProjection :=
  ∀ (I F L : Type) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom.hom.hom.left ≫
      (SpecialLinearCentralizerSchemeR6.specialGroup L I w).X.hom =
        pullback.snd (SpecialLinearCentralizerSchemeR6.specialGroup F I w).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap F L)))
end ExpectedExpressions
end Resume69WeightedGroupAudit

run_cmd do
  liftTermElabM do
    let privateName (n : Name) := Lean.mkPrivateNameCore
      `Feit.SpecialLinearWeightedGroupBaseChangeR69
      (`Feit.SpecialLinearWeightedGroupBaseChangeR69 ++ n)
    let closedName := privateName `toSpecial_comul_closed
    let transportName := privateName `toSpecial_comul_comp_closed
    for (target, expectedName) in #[
        (closedName, ``Resume69WeightedGroupAudit.expectedClosedComul),
        (transportName, ``Resume69WeightedGroupAudit.expectedClosedComulComp),
        (``SpecialLinearWeightedGroupBaseChangeR69.counit_square, ``Resume69WeightedGroupAudit.expectedCounit),
        (``SpecialLinearWeightedGroupBaseChangeR69.comul_square, ``Resume69WeightedGroupAudit.expectedComul),
        (``SpecialLinearWeightedGroupBaseChangeR69.equiv, ``Resume69WeightedGroupAudit.expectedEquiv),
        (``SpecialLinearWeightedGroupBaseChangeR69.equiv_toAlgEquiv, ``Resume69WeightedGroupAudit.expectedEquivUnderlying),
        (``SpecialLinearWeightedGroupBaseChangeR69.pullbackGroup, ``Resume69WeightedGroupAudit.expectedPullback),
        (``SpecialLinearWeightedGroupBaseChangeR69.groupIso, ``Resume69WeightedGroupAudit.expectedGroupIso),
        (``SpecialLinearWeightedGroupBaseChangeR69.groupIso_underlying, ``Resume69WeightedGroupAudit.expectedGroupUnderlying),
        (``SpecialLinearWeightedGroupBaseChangeR69.groupIso_projection, ``Resume69WeightedGroupAudit.expectedProjection)] do
      let info ← getConstInfo target
      if target == closedName || target == transportName then
        unless (match info with | .thmInfo _ => true | _ => false) do
          throwError "Closed comultiplication helper is not a theorem"
      let .defnInfo expectedInfo ← getConstInfo expectedName
        | throwError "Missing independent contract"
      unless info.levelParams.isEmpty && expectedInfo.levelParams.isEmpty do
        throwError "Unexpected universe parameters"
      let expected := expectedInfo.value
      for e in #[info.type, expected] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean full contract"
      Meta.check expected
      unless (← isDefEq info.type expected) do throwError "Complete expected TYPE differs: {target}"
      for e in #[(← instantiateMVars info.type), (← instantiateMVars expected)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison contract"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe or partial selected declaration"
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
      match info with
      | .defnInfo _ | .thmInfo _ => pure ()
      | _ => throwError "Unexpected selected kind"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected expression"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      for (label,e) in #[("TYPE",info.type),("VALUE",value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 65536 then throwError "Selected display exceeds65536chars"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY_LIMIT {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
      forallTelescope info.type fun xs result => do
        for (x,i) in xs.toList.zipIdx do
          let decl ← getFVarLocalDecl x
          logInfo m!"FEIT_DOMAIN {target} {i} {decl.userName}: {decl.type}"
        logInfo m!"FEIT_RESULT {target} domains={xs.size}: {result}"

feit_assert_module_axioms Feit.SpecialLinearWeightedGroupBaseChangeR69

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.SpecialLinearWeightedGroupBaseChangeR69
    | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data"
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial inventory"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
    match info with
    | .defnInfo _ | .thmInfo _ => pure ()
    | _ => throwError "Unexpected inventory kind"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory expression"
    logInfo m!"FEIT_INVENTORY {target}: {info.type}"
    logInfo m!"FEIT_INVENTORY_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_INVENTORY_TOTAL {data.constNames.size}"
  let privateName (n : Name) := Lean.mkPrivateNameCore
    `Feit.SpecialLinearWeightedGroupBaseChangeR69
    (`Feit.SpecialLinearWeightedGroupBaseChangeR69 ++ n)
  let closedName := privateName `toSpecial_comul_closed
  let transportName := privateName `toSpecial_comul_comp_closed
  -- Five roots at8192 and comul_square at32768: aggregate73728 charged pops.
  -- No imported VALUE expansion; positive requirements and child order unchanged.
  for (target, providers) in #[
      (``SpecialLinearWeightedGroupBaseChangeR69.equiv,
        #[``ScalarExtensionBialgebraMapR7.equiv,
          ``SpecialLinearWeightedGroupBaseChangeR69.counit_square,
          ``SpecialLinearWeightedGroupBaseChangeR69.comul_square]),
      (``SpecialLinearWeightedGroupBaseChangeR69.groupIso,
        #[``ScalarExtensionHopfPullbackR7.groupIso,
          ``ScalarExtensionHopfSpecR7.groupIso,
          ``SpecialLinearWeightedGroupBaseChangeR69.equiv]),
      (``SpecialLinearWeightedGroupBaseChangeR69.counit_square,
        #[``SpecialLinearWeightedBaseChangeR69.points_diagram]),
      (``SpecialLinearWeightedGroupBaseChangeR69.comul_square,
        #[``SpecialLinearWeightedBaseChangeR69.points_diagram, closedName, transportName]),
      (closedName,
        #[``SpecialLinearCentralizerHopfR6.comul_eq,
          ``SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial]),
      (transportName,
        #[closedName, ``SpecialLinearCentralizerCoordinateR6.toSpecial_comp, ``map_mul])] do
    let cap : Nat := if target == ``SpecialLinearWeightedGroupBaseChangeR69.comul_square then 32768 else 8192
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing provider VALUE"
    let mut pending := [value]
    let mut visited : Std.HashSet ExprStructEq := {}
    let mut seen : Array Name := #[]
    let mut count : Nat := 0
    for _ in [:cap] do
      if providers.all (fun n => seen.contains n) then break
      match pending with
      | [] => break
      | e :: rest =>
        pending := rest
        count := count+1
        let key : ExprStructEq := ⟨e⟩
        if visited.contains key then continue
        visited := visited.insert key
        match e with
        | .const n _ => if !seen.contains n then seen := seen.push n
        | .app f a => pending := f :: a :: pending
        | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
        | .letE _ t v b _ => pending := v :: b :: t :: pending
        | .mdata _ b | .proj _ _ b => pending := b :: pending
        | _ => pure ()
    for provider in providers do
      unless seen.contains provider do
        throwError "Required positive provider absent-or-cut: {target}:{provider} rawPops={count} pending={pending.length} pendingEmpty={pending.isEmpty} cap={cap} duplicatePopsCharged=true"
      logInfo m!"FEIT_PROVIDER {target}:{provider} nodes={count} pending={pending.length} positiveOnly=true"
