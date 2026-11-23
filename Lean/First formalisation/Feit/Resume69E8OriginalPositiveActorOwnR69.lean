import Feit.AxiomGate
import Feit.E8OriginalPositiveActorR69

/-! Independent same-positive-model contracts for the original E8 actor.
The full public propositions, all authored TYPE/VALUEs and actual cached
interfaces are checked/displayed. No proof-provider occurrence search is used.
Necessary named premises are included explicitly in the expected declarations;
unused lexical section instances are not presumed to survive elaboration.
No expected declaration calls a new mathematical theorem to prove its contract. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.proofs true
set_option pp.maxSteps 100000
set_option pp.deepTerms false
open Lean Meta Elab Command
open Feit CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open G2OriginalIsolatedOddR29
namespace Resume69E8PositiveActorAudit
universe uG uS uI uX uY uk

-- Independent types for the three elementary transport definitions.
def expectedCyclic :=
  ∀ {G : Type uG} {S : Type uS} [Group G] [Group S]
    (e : G ≃* S) (phi : MulAut G),
    Subgroup.zpowers phi ≃* Subgroup.zpowers (MulAut.congr e phi)

def expectedAmbient :=
  ∀ {G : Type uG} {S : Type uS} [Group G] [Group S]
    (e : G ≃* S) (phi : MulAut G),
    Ambient phi ≃* Ambient (MulAut.congr e phi)

def expectedTransport :=
  ∀ {G : Type uG} {S : Type uS} [Group G] [Group S]
    (e : G ≃* S) (phi : MulAut G) (psi : MulAut S)
    (hsame : MulAut.congr e phi = psi) (f : ℕ) (horder : orderOf phi = f)
    (natural : Ambient psi ≃* MulAut S)
    (hnormal : ∀ s : S, natural (SemidirectProduct.inl s) = MulAut.conj s)
    (hgenerator : natural (generatorElement psi) = psi),
    FieldRecognition phi f

-- Complete independent quantified contracts. Every intended section premise is
-- an explicit binder; include-on-definition cannot preserve unused premises.
def expectedBinding :=
  ∀ {G : Type} [Group G] [Fintype G] [simpleG : IsSimpleGroup G]
    {I : Type uI} {X : Type uX} {Y : Type uY} [Fintype I]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
    {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
    {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
    {k : Type uk} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (F : FieldAction C pin) (a0 : I)
    (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (f : ℕ) (hf : 0 < f)
    (K : Type) [Field K] [closedK : IsAlgClosed K] [charK : CharP K p]
    (H : Grp (Over (Spec (CommRingCat.of K)))) (Fp : End H)
    (ik : k →+* K)
    (e : G ≃* (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f))
    (x : I → Multiplicative K →* (AlgebraicSchemeActionR8.base K ⟶ H.X))
    (hpin : ∀ (a : I) (t : k),
      (e (pin.x a (Multiplicative.ofAdd t))).val = x a (Multiplicative.ofAdd (ik t)))
    (hpositive : ∀ (a : I) (t : K),
      (GroupSchemeFixedPointActionR8.pointEnd K Fp) (x a (Multiplicative.ofAdd t)) = x a (Multiplicative.ofAdd (t ^ p))),
  (∀ g : G, (e (F.phi g)).val = (GroupSchemeFixedPointActionR8.pointEnd K Fp) (e g).val) ∧
    MulAut.congr e F.phi = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf)

def expectedRecognition :=
  ∀ {G : Type} [Group G] [Fintype G] [simpleG : IsSimpleGroup G]
    {I : Type uI} {X : Type uX} {Y : Type uY} [Fintype I]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
    {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
    {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
    {k : Type uk} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (F : FieldAction C pin) (a0 : I)
    (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (f : ℕ) (hf : 0 < f) (hcard : Fintype.card k = p ^ f)
    (K : Type) [Field K] [closedK : IsAlgClosed K] [charK : CharP K p]
    (H : Grp (Over (Spec (CommRingCat.of K)))) (Fp : End H)
    (ik : k →+* K)
    (e : G ≃* (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f))
    (x : I → Multiplicative K →* (AlgebraicSchemeActionR8.base K ⟶ H.X))
    (hpin : ∀ (a : I) (t : k),
      (e (pin.x a (Multiplicative.ofAdd t))).val = x a (Multiplicative.ofAdd (ik t)))
    (hpositive : ∀ (a : I) (t : K),
      (GroupSchemeFixedPointActionR8.pointEnd K Fp) (x a (Multiplicative.ofAdd t)) = x a (Multiplicative.ofAdd (t ^ p)))
    (natural : Ambient (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) ≃* MulAut (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f))
    (hnormal : ∀ s : (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f), natural (SemidirectProduct.inl s) = MulAut.conj s)
    (hgenerator : natural (generatorElement (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf)) = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf)),
    FieldRecognition F.phi f

def expectedProper :=
  ∀ {G : Type} [Group G] [Fintype G] [simpleG : IsSimpleGroup G]
    {I : Type uI} {X : Type uX} {Y : Type uY} [Fintype I]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
    {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
    {p : ℕ} (hBN : SplitBNAxioms C p)
    {k : Type uk} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (F : FieldAction C pin) (f : ℕ) (A : FieldRecognition F.phi f),
    C.levi (∅ : Finset I) < ⊤

def expectedOriginal :=
  ∀ {G : Type} [Group G] [Fintype G] [simpleG : IsSimpleGroup G]
    {I : Type uI} {X : Type uX} {Y : Type uY} [Fintype I]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
    {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
    {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)
    {k : Type uk} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (F : FieldAction C pin) (a0 : I)
    (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (f : ℕ) (hf : 0 < f) (hcard : Fintype.card k = p ^ f)
    (K : Type) [Field K] [closedK : IsAlgClosed K] [charK : CharP K p]
    (H : Grp (Over (Spec (CommRingCat.of K)))) (Fp : End H)
    (ik : k →+* K)
    (e : G ≃* (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f))
    (x : I → Multiplicative K →* (AlgebraicSchemeActionR8.base K ⟶ H.X))
    (hpin : ∀ (a : I) (t : k),
      (e (pin.x a (Multiplicative.ofAdd t))).val = x a (Multiplicative.ofAdd (ik t)))
    (hpositive : ∀ (a : I) (t : K),
      (GroupSchemeFixedPointActionR8.pointEnd K Fp) (x a (Multiplicative.ofAdd t)) = x a (Multiplicative.ofAdd (t ^ p)))
    (natural : Ambient (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) ≃* MulAut (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f))
    (hnormal : ∀ s : (EndomorphismFixedPeriodR11.fixed (GroupSchemeFixedPointActionR8.pointEnd K Fp) f), natural (SemidirectProduct.inl s) = MulAut.conj s)
    (hgenerator : natural (generatorElement (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf)) = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf)),
  MulAut.congr e F.phi = (EndomorphismFixedPeriodR11.automorphism (GroupSchemeFixedPointActionR8.pointEnd K Fp) f hf) ∧
  orderOf F.phi = f ∧
  Function.Surjective (CyclicLiftSourceTransportR14.action F.phi) ∧
  Subgroup.center G = ⊥ ∧
  Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥ ∧
  C.levi (∅ : Finset I) < ⊤

private def clean (e : Expr) : Bool :=
  !e.hasSorry && !e.hasSyntheticSorry && !e.hasMVar && !e.hasFVar && !e.hasLooseBVars

private def showExpr (label : String) (target : Name) (e : Expr) : MetaM Unit := do
  let rendered := (← ppExpr e).pretty
  if rendered.length > 131072 then throwError "Expression display exceeds131072chars"
  logInfo m!"FEIT_{label} {target}: {rendered}"
  logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"

private def checkContract (target expectedName : Name) (theoremKind : Bool) : MetaM Unit := do
  let actual ← getConstInfo target
  let expectedInfo ← getConstInfo expectedName
  unless (match expectedInfo with | .defnInfo _ => true | _ => false) do
    throwError "Independent expected contract is not a definition"
  unless (match actual with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
    throwError "Authored declaration kind differs"
  if actual.isUnsafe || actual.isPartial || expectedInfo.isUnsafe || expectedInfo.isPartial then
    throwError "Unsafe/partial contract"
  let some expectedValue := expectedInfo.value? (allowOpaque := true)
    | throwError "Missing independent expected VALUE"
  unless clean actual.type && clean expectedInfo.type && clean expectedValue do
    throwError "Unclean stored contract"
  unless actual.levelParams.length == expectedInfo.levelParams.length do
    throwError "Independent universe count differs"
  let expectedConst ← mkConstWithFreshMVarLevels expectedName
  let expectedFamilyType ← inferType expectedConst
  let expected ← forallTelescope expectedFamilyType fun xs _ =>
    mkForallFVars xs (mkAppN expectedConst xs)
  unless (← isDefEq actual.type expected) do
    throwError "Complete independent TYPE differs for {target}"
  let actualLevels := actual.levelParams.map Level.param
  let expectedLevels ← expectedConst.constLevels!.mapM instantiateLevelMVars
  unless expectedLevels.length == actualLevels.length &&
      expectedLevels.all (fun u => actualLevels.contains u) &&
      actualLevels.all (fun u => expectedLevels.contains u) do
    throwError "Universe correspondence is not a bijection of rigid actual parameters"
  let expected ← instantiateMVars expected
  let actualType ← instantiateMVars actual.type
  unless clean expected && clean actualType do throwError "Unclean post-conversion contract"
  Meta.check expected
  Meta.check actualType
  if theoremKind then
    unless (← isProp expected) do throwError "Expected theorem contract is not Prop"
  logInfo m!"FEIT_COMPLETE_TYPE_PASS {target} expected={expectedName} actualLevels={actualLevels} expectedLevels={expectedLevels} rigidBijection=true"
  showExpr "INDEPENDENT_TYPE" target expected

end Resume69E8PositiveActorAudit
open Resume69E8PositiveActorAudit

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.E8OriginalPositiveActorR69
    let privateName (n : Name) := Lean.mkPrivateNameCore moduleName (moduleName ++ n)
    let contracts : Array (Name × Name × Bool) := #[
      (privateName `cyclicTransport, ``expectedCyclic, false),
      (privateName `ambientTransport, ``expectedAmbient, false),
      (privateName `recognitionTransport, ``expectedTransport, false),
      (``E8OriginalPositiveActorR69.positive_field_binding, ``expectedBinding, true),
      (``E8OriginalPositiveActorR69.original_field_recognition, ``expectedRecognition, false),
      (privateName `empty_levi_proper, ``expectedProper, true),
      (``E8OriginalPositiveActorR69.original_actor_and_properness, ``expectedOriginal, true)]
    let env ← getEnv
    let some owner := env.getModuleIdx? moduleName | throwError "Missing mathematical owner"
    for (target,expected,theoremKind) in contracts do
      unless env.getModuleIdxFor? target == some owner do throwError "Wrong actual declaration owner"
      checkContract target expected theoremKind
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing authored VALUE"
      unless clean info.type && clean value do throwError "Unclean authored expression"
      Meta.check value
      unless (← isDefEq (← inferType value) info.type) do
        throwError "Authored VALUE inferred/stored TYPE differs"
      logInfo m!"FEIT_AUTHORED_LEVELS {target}: {info.levelParams}"
      logInfo m!"FEIT_TEN_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      logInfo m!"FEIT_AUTHORED_AXIOMS {target}: {← Lean.collectAxioms target}"
      showExpr "TYPE" target info.type
      showExpr "VALUE" target value
      forallTelescope info.type fun xs result => do
        for (x,i) in xs.toList.zipIdx do
          let d ← getFVarLocalDecl x
          logInfo m!"FEIT_DOMAIN {target} {i} {d.userName} {reprStr d.binderInfo}: {d.type}"
        logInfo m!"FEIT_RESULT {target} domains={xs.size}: {result}"
    logInfo "FEIT_AUTHORED_CONTRACTS_PASS count=7"

feit_assert_module_axioms Feit.E8OriginalPositiveActorR69
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalPositiveActorR69.positive_field_binding
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalPositiveActorR69.original_actor_and_properness

run_cmd do
  liftTermElabM do
    let cached : Array Name := #[
      ``EndomorphismFixedPeriodR11.automorphism,
      ``EndomorphismFixedPeriodR11.automorphism_val,
      ``GroupSchemeFixedPointActionR8.pointEnd,
      ``CarterSimpleFieldPeriodR21.generatedRoots_univ_eq_top,
      ``CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree,
      ``G2OriginalIsolatedOddR29.action_eq,
      ``G2SplitOriginalGeometryR31.center_eq_bot,
      ``G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot,
      ``CarterTorusPCoreR15.levi_empty]
    for target in cached do
      let info ← getConstInfo target
      if info.isUnsafe || info.isPartial || !(clean info.type) then
        throwError "Unclean/unsafe cached interface"
      Meta.check info.type
      let axioms ← Lean.collectAxioms target
      for a in axioms do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "Nonstandard cached axiom"
      logInfo m!"FEIT_CACHED_LEVELS {target}: {info.levelParams}"
      logInfo m!"FEIT_CACHED_TYPE_FLAGS {target}: sorry={info.type.hasSorry} synthetic={info.type.hasSyntheticSorry} mvar={info.type.hasMVar} fvar={info.type.hasFVar} loose={info.type.hasLooseBVars}"
      logInfo m!"FEIT_CACHED_AXIOMS {target}: {axioms}"
      showExpr "CACHED_TYPE" target info.type
    logInfo "FEIT_CACHED_INTERFACES_PASS count=9; no positive proof-provider searches"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.E8OriginalPositiveActorR69
  let some idx := env.getModuleIdx? moduleName | throwError "Missing mathematical module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing mathematical inventory"
  if data.constNames.isEmpty then throwError "Empty mathematical inventory"
  for target in data.constNames do
    unless env.getModuleIdxFor? target == some idx do throwError "Serialized inventory owner differs"
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inventory declaration"
    match info with
    | .defnInfo _ | .thmInfo _ => pure ()
    | _ => throwError "Unexpected mathematical inventory kind"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
    unless clean info.type && clean value do throwError "Unclean mathematical inventory"
    logInfo m!"FEIT_INVENTORY {target} levels={info.levelParams}: {info.type}"
    logInfo m!"FEIT_INVENTORY_TEN_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_INVENTORY_TOTAL {data.constNames.size}"
