import Mathlib.Lean.Elab.Term
import Feit.E8OriginalReturnDataMatchedR63
import Feit.E8FiveTensorSquareSourceR54

/-! Derive the square-extension family from the SAME eighteen original returned
payloads. Both mathematical constructions are retained opaque proof terms;
this module does not select another Xi, W or T and does not assume a tensor,
square extension, common return or matched outcome. The prescribed-character
and full-actor continuation remains a separate application. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalSameReturnSquareR66

/-- Unpack the already-derived SAME tensor in a small ordinary proof context. -/
private theorem tensor_input_of_nonempty
    {K G V κ : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup V] [Module K V]
    (mat : CoxeterMatrix κ) (param : κ → ℚ)
    (rho : Representation K G V)
    (Psi : CoxeterHeckePresentationR2.Algebra K mat (fun i => (param i : K)) ≃ₐ[K]
      Representation.IntertwiningMap rho rho)
    (s : ℚ) (D : (Module.End K V)ˣ)
    (hTensorWitness : Nonempty (RationalA4TensorWitnessR21.Witness K mat param rho Psi s D)) :
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
        CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      RationalA4TensorActionR19.Holds s hs rho
        (RationalA4TensorWitnessR21.tensorRealization K mat param rho Psi s eH) D := by
  exact hTensorWitness.elim fun tensor =>
    ⟨tensor.nonzero, tensor.decomposition, tensor.parameters, tensor.action⟩

section ClosureDiagnostic
open Lean Meta Elab Tactic

-- All bookkeeping uses imported value-backed types; no new inductive or structure.
-- Counts0-26 retain their positions;15 now counts seeded TYPE/VALUE roots,
--21 is the combined contextual local/mvar ID cut. New27-30 count expanded
--locals, hidden nondependent values, local TYPE roots and visible VALUE roots.
--One total4096-node/32-ID dependency walk replaces the assignment-root scan.
private def e8ClosureClip (n : Nat) (s : String) : String :=
  String.ofList (s.toList.take n)

private def e8ClosureBump (r : IO.Ref (Array Nat)) (i : Nat) : IO Unit :=
  r.modify fun c => c.set! i (c[i]! + 1)

private def e8ClosureFlag (r : IO.Ref (Array Nat)) (i : Nat) : IO Unit :=
  r.modify fun c => c.set! i 1

private def e8ClosureName (r : IO.Ref (Array Nat)) (n : Name) : IO String := do
  let s := n.toString
  if s.length > 128 then e8ClosureFlag r 10
  return e8ClosureClip 128 s

private def e8ClosureLine (r : IO.Ref (Array Nat)) (s : String) : IO Unit := do
  let c ← r.get
  if c[3]! >= 16 then
    e8ClosureFlag r 8
  else
    if s.length > 1536 then e8ClosureFlag r 8
    IO.eprintln (e8ClosureClip 1536 s)
    (← IO.getStderr).flush
    e8ClosureBump r 3

private def e8ClosureRoot (r : IO.Ref (Array Nat)) (lctx : LocalContext)
    (mctx : MetavarContext) (ownerId : Name) (selected : LocalDecl) : IO Unit := do
  let owner ← e8ClosureName r ownerId
  let rawSelected ← e8ClosureName r selected.fvarId.name
  let selectedName ← e8ClosureName r selected.userName
  let hidden := selected.isLet (allowNondep := true) && selected.value?.isNone
  if hidden then e8ClosureBump r 28
  e8ClosureBump r 27
  e8ClosureBump r 29
  e8ClosureBump r 15
  if selected.type.hasExprMVar then e8ClosureBump r 12
  if selected.type.hasLevelMVar then e8ClosureBump r 13
  e8ClosureLine r s!"E8_DEPENDENCY_SELECTED owner={owner} raw={rawSelected} name={selectedName} index={selected.index} root=TYPE hasFVar={selected.type.hasFVar} hasExprMVar={selected.type.hasExprMVar} hasLevelMVar={selected.type.hasLevelMVar} visibleValue={selected.value?.isSome} hiddenNondepValue={hidden} closureCertified=false"
  let mut used := 0
  let mut pruned := 0
  let mut missingOwner := 0
  let mut depthCut := false
  let mut recent : List String := []
  -- Owner identity is (saved-before-close versus mvar-declaration, UNCLIPPED ID).
  -- The final Bool distinguishes local from metavariable expansions; the initial
  -- selected local costs one ID. Clipped display names are never identity keys.
  let mut visited : List (Bool × Name × Name × Bool) :=
    [(false, ownerId, selected.fvarId.name, false)]
  let emit : String → IO Unit := fun message => do
    let c ← r.get
    if c[2]! < 8 then
      e8ClosureLine r message
      e8ClosureBump r 2
    else
      e8ClosureFlag r 7
  let mut stack : List (Expr × Nat × String × List String × LocalContext × Name × Bool) :=
    [(selected.type, 0, "hTensor.TYPE", [], lctx, ownerId, false)]
  match selected.value? with
  | some value =>
    e8ClosureBump r 30
    e8ClosureBump r 15
    if value.hasExprMVar then e8ClosureBump r 12
    if value.hasLevelMVar then e8ClosureBump r 13
    stack := stack ++ [(value, 0, "hTensor.VISIBLE_VALUE", [], lctx, ownerId, false)]
  | none => pure ()
  -- ONE shared budget replaces the former mainGoal.assignment traversal.
  while !stack.isEmpty && used < 4096 do
    let (e, depth, path, near, ownerCtx, scopeId, scopeIsMvar) :: rest := stack | break
    stack := rest
    used := used + 1
    e8ClosureBump r 0
    if !e.hasFVar && !e.hasExprMVar then
      pruned := pruned + 1
      e8ClosureBump r 17
    else if depth > 256 then
      depthCut := true
      e8ClosureFlag r 6
    else
      let scopeRaw ← e8ClosureName r scopeId
      let scope := (if scopeIsMvar then "mvarDecl:" else "savedGoal:") ++ scopeRaw
      let child := fun (e' : Expr) (part : String) (ns : List String) =>
        (e', depth + 1, e8ClosureClip 256 (path ++ part), ns, ownerCtx, scopeId, scopeIsMvar)
      if path.length + 12 > 256 then e8ClosureFlag r 9
      match e with
      | .fvar id =>
        let goalDecl := lctx.find? id
        let ownerDecl := ownerCtx.find? id
        if goalDecl.isNone then e8ClosureBump r 25
        match ownerDecl with
        | some d =>
          e8ClosureBump r 16
          let n ← e8ClosureName r d.userName
          let raw ← e8ClosureName r id.name
          if recent.length >= 8 then e8ClosureFlag r 11
          recent := (s!"{scope}:{n}#{d.index}" :: recent).take 8
          let key := (scopeIsMvar, scopeId, id.name, false)
          if visited.contains key then
            e8ClosureBump r 20
          else if visited.length >= 32 then
            let c ← r.get
            if c[21]! == 0 then
              emit s!"E8_DEPENDENCY_BOUNDARY kind=contextualIdCap limit=32 owner={scope} raw={raw} depth={depth} path={path}"
            e8ClosureFlag r 21
          else
            visited := key :: visited
            e8ClosureBump r 27
            e8ClosureBump r 29
            let typePart := s!".localTYPE({raw}:{n})"
            let valuePart := s!".localVALUE({raw}:{n})"
            if path.length + typePart.length > 256 || path.length + valuePart.length > 256 then
              e8ClosureFlag r 9
            -- Hidden nondependent-have values may be type-incorrect. Never open them.
            if d.isLet (allowNondep := true) && d.value?.isNone then e8ClosureBump r 28
            match d.value? with
            | some value =>
              e8ClosureBump r 30
              stack := child d.type typePart near :: child value valuePart near :: stack
            | none => stack := child d.type typePart near :: stack
        | none =>
          missingOwner := missingOwner + 1
          e8ClosureBump r 1
        if goalDecl.isNone || ownerDecl.isNone then
          let raw ← e8ClosureName r id.name
          emit s!"E8_DEPENDENCY_FVAR root=hTensor owner={scope} raw={raw} presentGoal={goalDecl.isSome} presentOwner={ownerDecl.isSome} depth={depth} path={path} binders={String.intercalate "/" near} recentKnown={String.intercalate "/" recent}"
      | .mvar id =>
        -- Its ordinary assignment is owned by this immutable mvar declaration.
        let key := (true, id.name, id.name, true)
        if visited.contains key then
          e8ClosureBump r 20
        else if visited.length >= 32 then
          let c ← r.get
          if c[21]! == 0 then
            emit s!"E8_DEPENDENCY_BOUNDARY kind=contextualIdCap limit=32 owner={scope} depth={depth} path={path}"
          e8ClosureFlag r 21
        else
          visited := key :: visited
          e8ClosureBump r 18
          let raw ← e8ClosureName r id.name
          match mctx.findDecl? id with
          | none =>
            e8ClosureBump r 24
            emit s!"E8_DEPENDENCY_BOUNDARY kind=missingDecl raw={raw} owner={scope} depth={depth} path={path}"
          | some md =>
            match mctx.getExprAssignmentCore? id with
            | some value =>
              e8ClosureBump r 19
              if value.hasLevelMVar then e8ClosureBump r 26
              stack := (value, depth + 1, e8ClosureClip 256 (path ++ ".assignment"),
                near, md.lctx, id.name, true) :: stack
            | none =>
              if (mctx.getDelayedMVarAssignmentCore? id).isSome then
                e8ClosureBump r 22
                emit s!"E8_DEPENDENCY_BOUNDARY kind=delayedOnly raw={raw} owner={scope} depth={depth} path={path}"
              else
                e8ClosureBump r 23
                emit s!"E8_DEPENDENCY_BOUNDARY kind=unassigned raw={raw} owner={scope} depth={depth} path={path}"
      | .app f a =>
        stack := child f ".fn" near :: child a ".arg" near :: stack
      | .lam n t b _ | .forallE n t b _ =>
        let name ← e8ClosureName r n
        if near.length >= 12 then e8ClosureFlag r 11
        let ns := (name :: near).take 12
        stack := child t ".domain" near :: child b ".body" ns :: stack
      | .letE n t v b _ =>
        let name ← e8ClosureName r n
        if near.length >= 12 then e8ClosureFlag r 11
        let ns := (name :: near).take 12
        stack := child t ".letType" near :: child v ".letValue" near ::
          child b ".letBody" ns :: stack
      | .mdata _ b => stack := child b ".mdata" near :: stack
      | .proj _ _ b => stack := child b ".proj" near :: stack
      | .bvar _ | .sort _ | .const _ _ | .lit _ => pure ()
  let nodeCut := !stack.isEmpty
  if nodeCut then e8ClosureFlag r 5
  let c ← r.get
  let visibleDependencyWalkComplete := !nodeCut && !depthCut && c[21]! == 0 &&
    c[22]! == 0 && c[23]! == 0 && c[24]! == 0
  e8ClosureLine r s!"E8_DEPENDENCY_ROOT root=hTensor.TYPE_AND_VISIBLE_VALUE owner={owner} fuel=4096 used={used} pruned={pruned} pending={stack.length} contextualIds={visited.length} missingOwner={missingOwner} visibleDependencyWalkComplete={visibleDependencyWalkComplete} nodeCut={nodeCut} depthCut={depthCut} hiddenNondepValues={c[28]!} closureCertified=false"

private def e8ClosureCapture (lctx : LocalContext) (mctx : MetavarContext)
    (savedGoal : MVarId)
    (errorsBeforeCheckedClose errorsAfterCheckedClose : Bool) : IO Unit := do
  let r ← IO.mkRef (Array.replicate 31 (0 : Nat))
  let mut locals := 0
  let mut matchCount := 0
  let mut selected : Option LocalDecl := none
  for d in lctx do
    if locals >= 256 then
      e8ClosureFlag r 4
      break
    locals := locals + 1
    if d.userName == `hTensor then
      matchCount := matchCount + 1
      selected := some d
  let owner ← e8ClosureName r savedGoal.name
  let c ← r.get
  e8ClosureLine r s!"E8_DEPENDENCY_CONTEXT phase=after_checked_exact savedGoal={owner} inspected={locals} localCut={c[4]!} hTensorMatches={matchCount} ownerContext=saved_main_goal errorsBeforeCheckedClose={errorsBeforeCheckedClose} errorsAfterCheckedClose={errorsAfterCheckedClose}"
  if c[4]! != 0 || matchCount != 1 then
    e8ClosureBump r 14
    e8ClosureLine r "E8_DEPENDENCY_ROOT root=hTensor.TYPE unavailable=true kind=censusCutOrNonuniqueName closureCertified=false"
  else
    match selected with
    | none =>
      e8ClosureBump r 14
      e8ClosureLine r "E8_DEPENDENCY_ROOT root=hTensor.TYPE unavailable=true kind=missingSelectedDeclaration closureCertified=false"
    | some d => e8ClosureRoot r lctx mctx savedGoal.name d
  let c ← r.get
  e8ClosureLine r s!"E8_DEPENDENCY_SUMMARY pops={c[0]!} missingOwner={c[1]!} printedEvents={c[2]!} linesBeforeSummary={c[3]!} localCut={c[4]!} nodeCut={c[5]!} depthCut={c[6]!} eventCut={c[7]!} textCut={c[8]!} pathCut={c[9]!} nameCut={c[10]!} nearCut={c[11]!} mvarRoots={c[12]!} levelRoots={c[13]!} unavailableRoots={c[14]!} seededRoots={c[15]!} knownOwnerFVars={c[16]!} pruned={c[17]!} lookedUpMVars={c[18]!} expandedAssignments={c[19]!} repeatedEdges={c[20]!} contextualIdCut={c[21]!} delayedOnly={c[22]!} unassigned={c[23]!} missingDecl={c[24]!} missingGoal={c[25]!} assignedLevelValues={c[26]!} expandedLocals={c[27]!} hiddenNondepValues={c[28]!} localTypeRoots={c[29]!} visibleValueRoots={c[30]!} finalDeclarationClosureCertified=false"


elab "e8_closure_exact " t:term : tactic => do
  let savedGoal ← getMainGoal
  let savedOwner ← savedGoal.getDecl
  let errorsBeforeCheckedClose : Bool := (← Lean.Core.getMessageLog).hasErrors
  closeMainGoalUsing `exact fun target _ => do
    let value ← elabTermEnsuringType t target
    return value
  let errorsAfterCheckedClose : Bool := (← Lean.Core.getMessageLog).hasErrors
  -- Reached only if the normal checked close returned; no catch or second check.
  let mctx ← getMCtx
  liftM (m := IO) (e8ClosureCapture savedOwner.lctx mctx savedGoal
    errorsBeforeCheckedClose errorsAfterCheckedClose)

end ClosureDiagnostic

-- Exact stored private names: preserve numeral0 through installed Lean APIs.
local macro "e8TensorReturnPrivate" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.E8OriginalReturnDataMatchedR63
    `Feit.E8OriginalGivenPrincipalMatchedR58.tensor_from_return_data)).raw⟩

local macro "e8TensorSquarePrivate" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.E8FiveTensorSquareSourceR54
    `Feit.E8FiveTensorSquareSourceR54.tensor_square_extensions)).raw⟩

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17


variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)
  (u : D.W) (hu : C.imageSimple u (∅ : Finset I) = ∅)
  (lam : C.levi (∅ : Finset I) →* ℂˣ)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)))


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => (linearCharacterRepresentation lam)
local notation "J" => (∅ : Finset I)
local notation "hJempty" => (Finset.empty_subset b.support)


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})


variable (Kalg : Type) [Field Kalg]
  (Dstar : Grp (Over (Spec (CommRingCat.of Kalg))))
  (L : AddSubgroup TypeA4PairGlueLatticeR20.WeightPair)
  (coordinates : E8A4PairCentralIsogenyStatementR57.TorusCoordinates Kalg L Dstar)
  (sD : AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X)
  (rootStar : I → L) (rootCoroot : I → L → ℤ)
  (dualAction : D.W →* MulAut (AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X))
  (hinput : E8OriginalPrincipalRootDictionaryR57.OriginalPrincipalRootInput
    Kalg Dstar L coordinates C (original_geometry C hstruct hroot hlevi) (allBaseChoices C)
    lam sD rootStar rootCoroot dualAction)
  (hpointOrder : orderOf sD = 5)
  (Qroot : RootPairing
    {a : I // E8OriginalPrincipalRootDictionaryR57.rootValue
      Kalg Dstar L coordinates (rootStar a) sD = 1} ℚ X Y)
  (betaRoot : Qroot.Base)
  (hQroot : ∀ a, Qroot.root a = P.root a.val)
  (hrootPositive : ∀ a, betaRoot.IsPos a ↔ b.IsPos a.val)


variable [hQcrystal : Qroot.IsCrystallographic]
  [hQreduced : Qroot.IsReduced]
  (coordinate : X →ₗ[ℚ] E8A4RestrictedPositiveSupportR58.V)
  (hinj : Function.Injective coordinate)
  (hcoordinatePositive : ∀ a, betaRoot.IsPos a ↔
    E8A4RestrictedPositiveSupportR58.Positive (coordinate (Qroot.root a)))
  (hcoverage : ∀ x, E8A4RestrictedPositiveSupportR58.Positive x →
    ∃ a, coordinate (Qroot.root a) = x)
  (hnatural : ∀ a, coordinate (P.root a) =
    (TypeA4LatticeRationalFormR20.center (rootStar a).val.1,
      TypeA4LatticeRationalFormR20.center (rootStar a).val.2))
  (hpairing : ∀ a a', P.pairing a a' =
    TypeA4PairGlueFormR20.pairForm (rootStar a).val (rootStar a').val)
  (hrootAction : ∀ a, coordinate ((C.rootWeyl u) • P.root a) =
    (TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).1),
      TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).2)))



variable
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi (∅ : Finset I),
    Xi (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) = (linearCharacterRepresentation lam) l)
  (f : ℕ) (horder : orderOf F.phi = f) (hweyl : u ^ f = 1)
  (hpfield : orderOf (p : ZMod 5) = 4) (hfour : 4 ∣ orderOf F.phi)
  (hlam : orderOf lam = 5)

local notation "r18Hirr" => (linearCharacterRepresentation_irreducible lam)
local notation "r18Hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "r18Model" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext r18Hirr hB
local notation "r18Field" => FiniteCyclotomicRealisation.field (r18Model)
local notation "r18Lower" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext r18Hirr hB
local notation "r18Space" => standardInducedSpace C (standardGeometry C (hg)) J hJempty rho
local notation "r18Induced" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (r18Lower) (LeviSplit.projection (LeviGeometry.full (hg) b J hJempty)))
local notation "r18Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local notation "r18Comparison" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext r18Hirr hB (hg) hJempty

section InverseInstances
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom := RingHomInvPair.of_ringEquiv gamma
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom := RingHomInvPair.of_ringEquiv_symm gamma

include hSimple hproduct htwo hunramified hequal hG1 hG2
  hpfield hfour hlam hQcrystal hQreduced hinput hpointOrder hQroot hrootPositive
  hinj hcoordinatePositive hcoverage hnatural hpairing hrootAction hBasis hAbsolute in
set_option maxHeartbeats 400000 in
/-- The actual retained tensor produces square extensions and their responses
on the same coefficient model and selected normalization family. -/
theorem square_extensions_from_return_data
    [hLowerNormal : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))).Normal]
    [hRadicalNormal : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal]
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJempty u hu rho r18Hirr Xi hext hB f horder hweyl)
    (T : Finset (X ⧸ C.rootSpan J))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q)
    (hgen : ∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
      NonnegativeCombination T q)
    (A0 : T → Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho))
      (Representation.coind (C.parabolic b J).subtype (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho)))
    (param : T → ℚ)
    (hA : ∀ i : T,
      A0 i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho)
        (C.representative (chosenWeyl C (hBN) (hroot hstruct) (hg)
          (allBaseChoices C) J rho i (hTall i i.property))) ∧
      A0 i ≠ 0 ∧ 1 < param i ∧
      (A0 i).toLinearMap * (A0 i).toLinearMap =
        ((param i : ℂ) - 1) • (A0 i).toLinearMap +
          (param i : ℂ) • (1 : Module.End ℂ
            (Representation.coindV (C.parabolic b J).subtype (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho))) ∧
      LinearIndependent ℂ ![(A0 i).toLinearMap, 1])
    (hodd : ∀ i j : T, ¬Even ((matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin) i j) → param i = param j)
    (Q : (Module.End ℂ r18Space)ˣ) (tau : Equiv.Perm ↥T)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
      (hroot hstruct) (hg) F J hJempty u hu rho Xi hext W.extension.z)
    (haction : ∀ i : T,
      (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
        c • (tau i : X ⧸ C.rootSpan J)) ∧
      Q.val.comp ((A0 i).toLinearMap.comp Q.inv) = (A0 (tau i)).toLinearMap ∧
      param i = param (tau i))
    (hM : ∀ i j, (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin) (tau i) (tau j) = (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin) i j)
    (hpar : ∀ i, param (tau i) = param i)
    (Psi : CoxeterHeckePresentationR2.Algebra r18Field (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
      (fun i : T => (param i : r18Field)) ≃ₐ[r18Field]
        Representation.IntertwiningMap (r18Induced) (r18Induced))
    (hPsi : ∀ i : T,
      (Psi (CoxeterHeckePresentationR2.generator r18Field (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
        (fun j : T => (param j : r18Field)) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.2) :
    let hirr := linearCharacterRepresentation_irreducible lam
    let K := r18Field
    let RK := r18Induced
    let CP := CarterOriginalCoefficientPeriodR16.space C (hg) J hJempty (r18Lower)
    let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
    let E := W.extension.E
    let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
      C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB f horder hweyl W.extension
    let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param RK Psi
    let line := CyclicLiftQuotientR14.transportedLine F.phi
      (C.levi J) (C.representative u) (F.levi_map J) (r18Hn) f horder
      (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C J u f hweyl)
    let s := W.extension.z
      ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U ∧
      (4 ∣ orderOf F.phi →
      ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
        ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
            ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
          let n := fun i => Fin (d₀ i)
          let pn := fun k : Fin m × Fin m => n k.1 × n k.2
          let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
          let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
          ∃ j0 : ∀ k, pn k,
          ∀ {Vτ : Type*} [AddCommGroup Vτ] [Module K Vτ]
            (τ : Representation K G Vτ) [Representation.IsIrreducible τ]
            (intertwiner : Representation.IntertwiningMap τ (RK)), intertwiner ≠ 0 →
          ∃ k, ∃ t : Representation.Equiv τ
              (RationalHeckeCornerR2.rationalImage pn ET (RK) alphaT k (j0 k)).range.toRepresentation,
            ∃ B : (Matrix (pn k) (pn k) K)ˣ,
              ∃ b₀ : Matrix (pn k) (pn k) ℚ,
                B.val = b₀.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
                ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient (F.phi ^ 2)) Vτ,
                  Representation.IsIrreducible R ∧
                  (∀ g, R (SemidirectProduct.inl g) = τ g) ∧
                  (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement (F.phi ^ 2)) x)).val : CP) =
                    (U ^ 2).val (MatrixComponentRangeR14.component pn (RK) Phi k B.inv ((t x).val : CP))) ∧
                  ∀ (γ : K ≃+* K)
                    (hfield : ∀ x : K, (x : ℂ) ∈ characterField (Representation.character (linearCharacterRepresentation lam)) → γ x = x),
                    ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
                      C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB
                      f horder hweyl E γ,
                    ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom Vτ Vτ,
                      RationalHeckeSemilinearR2.FixesRationalAction (RK) alphaT γ response.AC ∧
                      (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
                      ∀ a x, Sτ (R a x) =
                        (CyclicSquareAmbientR19.restrictedCharacter F.phi (line response.nu)
                          (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal (F.phi ^ 2)) a) : K) •
                            R a (Sτ x)) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_E8_SQUARE_STAGE 00_TACTIC_ENTRY"
      (← IO.getStderr).flush
  intro hirr K RK CP M E U alphaH line s
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_E8_SQUARE_STAGE 10_BEFORE_TENSOR"
      (← IO.getStderr).flush
  have hTensor : Nonempty (RationalA4TensorWitnessR21.Witness K M param RK Psi s U) :=
    e8TensorReturnPrivate
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (u := u) (hu := hu) (lam := lam) (hB := hB)
    (Kalg := Kalg) (Dstar := Dstar) (L := L)
    (coordinates := coordinates) (sD := sD) (rootStar := rootStar)
    (rootCoroot := rootCoroot) (dualAction := dualAction)
    (hinput := hinput) (hpointOrder := hpointOrder)
    (Qroot := Qroot) (betaRoot := betaRoot) (hQroot := hQroot)
    (hrootPositive := hrootPositive) (coordinate := coordinate)
    (hinj := hinj) (hcoordinatePositive := hcoordinatePositive)
    (hcoverage := hcoverage) (hnatural := hnatural) (hpairing := hpairing)
    (hrootAction := hrootAction) (Xi := Xi) (hext := hext)
    (f := f) (horder := horder) (hweyl := hweyl) (hpfield := hpfield)
    (hfour := hfour) (hlam := hlam)
    (hLowerNormal := hLowerNormal) (hRadicalNormal := hRadicalNormal)
    W T hTall hlin hrays hgen A0 param hA hodd Q tau hQ haction hM hpar Psi hPsi
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_E8_SQUARE_STAGE 11_AFTER_TYPED_TENSOR"
      (← IO.getStderr).flush
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_E8_SQUARE_STAGE 20_AFTER_TENSOR"
      (← IO.getStderr).flush
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_E8_SQUARE_STAGE 30_BEFORE_SQUARE"
      (← IO.getStderr).flush
  e8_closure_exact e8TensorSquarePrivate hBasis hAbsolute
    M param s RK alphaH F.phi E W.extension.restriction
    (Response := fun gamma => CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB f horder hweyl E gamma)
    (S := fun _ response => response.AC)
    (nu := fun _ response => line response.nu)
    (Allowed := fun gamma => ∀ x : K,
      (x : ℂ) ∈ characterField (Representation.character (linearCharacterRepresentation lam)) → gamma x = x)
    (fun gamma hfield =>
      Exists.imp (fun response h => h.2)
        (CarterFiniteModelRationalReturnR18.exists_rational_response
          C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB
          f horder hweyl W
          (fun i : T => ⟨i.val, hTall i i.property, hrays i i.property⟩)
          M param Psi hPsi gamma hfield))
    (fun _ response => response.ambient_return)
    (tensor_input_of_nonempty M param RK Psi s U hTensor)
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_E8_SQUARE_STAGE 40_AFTER_SQUARE_APPLICATION"
      (← IO.getStderr).flush
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_E8_SQUARE_STAGE 50_AFTER_FINAL_OBLIGATION"
      (← IO.getStderr).flush

end InverseInstances
end Feit.E8OriginalSameReturnSquareR66
