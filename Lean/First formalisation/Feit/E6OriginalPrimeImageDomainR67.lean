import Mathlib.Lean.Elab.Term
import Feit.E6PreConjugationPositiveDomainR66
import Feit.E6TwistedAntiOriginalCoordinatesR52
import Feit.GroupSchemeImageAutomorphismR8
import Feit.ClosedGroupSchemeFactorR8
import Feit.ImportedCategoryTheoryMonoidalCartesianGrpLimitsR8

/-! Original E6 pre-Lang multiplication image and prime Frobenius.
The precise cited inputs are the original folded B3 and pinned cocharacter
maps, literal v2 multiplication, its actual reduced prime image and canonical
Frobenius law. The image restriction, original subgroup join and positive
Domain are constructed. No Domain, hBimage or hBGPsi is a primitive.
Borel/MT scheme-image and affine-test Frobenius clauses are explicit standard
translations of the cited algebraic-group statements, not verbatim formulas.
No product-scheme isomorphism or infinitesimal-kernel triviality is asserted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6OriginalPrimeImageDomainR67

section ClosureDiagnostic
open Lean Meta Elab Tactic

-- All bookkeeping uses imported value-backed types; no new inductive or structure.
-- Counts: pops, missing, printedEvents, lines, localCut, nodeCut, depthCut,
-- eventCut, textCut, pathCut, nameCut, nearCut, mvarRoots, levelRoots,
-- unavailableRoots, scannedRoots, knownOwnerFVars, pruned; then
-- lookedUpMVars, expandedAssignments, repeatedEdges, mvarCut, delayedOnly,
-- unassigned, missingDecl, missingGoal, assignedLevelValues.
private def e6ImageClosureClip (n : Nat) (s : String) : String :=
  String.ofList (s.toList.take n)

private def e6ImageClosureBump (r : IO.Ref (Array Nat)) (i : Nat) : IO Unit :=
  r.modify fun c => c.set! i (c[i]! + 1)

private def e6ImageClosureFlag (r : IO.Ref (Array Nat)) (i : Nat) : IO Unit :=
  r.modify fun c => c.set! i 1

private def e6ImageClosureName (r : IO.Ref (Array Nat)) (n : Name) : IO String := do
  let s := n.toString
  if s.length > 128 then e6ImageClosureFlag r 10
  return e6ImageClosureClip 128 s

private def e6ImageClosureLine (r : IO.Ref (Array Nat)) (s : String) : IO Unit := do
  let c ← r.get
  if c[3]! >= 16 then
    e6ImageClosureFlag r 8
  else
    if s.length > 1536 then e6ImageClosureFlag r 8
    IO.eprintln (e6ImageClosureClip 1536 s)
    (← IO.getStderr).flush
    e6ImageClosureBump r 3

private def e6ImageClosureRoot (r : IO.Ref (Array Nat)) (lctx : LocalContext)
    (mctx : MetavarContext) (rootId : MVarId) (label owner : String) (root : Expr)
    (fuel : Nat) : IO Unit := do
  e6ImageClosureBump r 15
  if root.hasExprMVar then e6ImageClosureBump r 12
  if root.hasLevelMVar then e6ImageClosureBump r 13
  let mut used := 0
  let mut pruned := 0
  let mut missingOwner := 0
  let mut depthCut := false
  let mut recent : List String := []
  let mut visited : List MVarId := [rootId] -- root lookup already charged below
  let emit : String → IO Unit := fun message => do
    let c ← r.get
    if c[2]! < 8 then
      e6ImageClosureLine r message
      e6ImageClosureBump r 2
    else
      e6ImageClosureFlag r 7
  -- Each assignment frame carries its permitted local context; no context scan.
  let mut stack : List (Expr × Nat × String × List String × LocalContext × String) :=
    [(root, 0, label, [], lctx, "CAPTURED_GOAL")]
  while !stack.isEmpty && used < fuel do
    let c ← r.get
    if c[0]! >= 32768 then break
    let (e, depth, path, near, ownerCtx, scope) :: rest := stack | break
    stack := rest
    used := used + 1
    e6ImageClosureBump r 0
    if !e.hasFVar && !e.hasExprMVar then
      pruned := pruned + 1
      e6ImageClosureBump r 17
    else if depth > 256 then
      depthCut := true
      e6ImageClosureFlag r 6
    else
      let child := fun (e' : Expr) (part : String) (ns : List String) =>
        (e', depth + 1, e6ImageClosureClip 256 (path ++ part), ns, ownerCtx, scope)
      if path.length + 12 > 256 then e6ImageClosureFlag r 9
      match e with
      | .fvar id =>
        let goalDecl := lctx.find? id
        let ownerDecl := ownerCtx.find? id
        if goalDecl.isNone then e6ImageClosureBump r 25
        match ownerDecl with
        | some d =>
          e6ImageClosureBump r 16
          let n ← e6ImageClosureName r d.userName
          if recent.length >= 8 then e6ImageClosureFlag r 11
          recent := (s!"{scope}:{n}#{d.index}" :: recent).take 8
        | none =>
          missingOwner := missingOwner + 1
          e6ImageClosureBump r 1
        if goalDecl.isNone || ownerDecl.isNone then
          let raw ← e6ImageClosureName r id.name
          emit s!"E6_IMAGE_CLOSURE_FVAR root={label} owner={scope} raw={raw} presentGoal={goalDecl.isSome} presentOwner={ownerDecl.isSome} depth={depth} path={path} binders={String.intercalate "/" near} recentKnown={String.intercalate "/" recent}"
      | .mvar id =>
        if visited.contains id then
          -- A repeated edge is not a claim that this graph contains a cycle.
          e6ImageClosureBump r 20
        else if visited.length >= 32 then
          let c ← r.get
          if c[21]! == 0 then
            emit s!"E6_IMAGE_CLOSURE_BOUNDARY kind=mvarIdCap limit=32 owner={scope} depth={depth} path={path}"
          e6ImageClosureFlag r 21
        else
          visited := id :: visited
          e6ImageClosureBump r 18
          let raw ← e6ImageClosureName r id.name
          match mctx.findDecl? id with
          | none =>
            e6ImageClosureBump r 24
            emit s!"E6_IMAGE_CLOSURE_BOUNDARY kind=missingDecl raw={raw} owner={scope} depth={depth} path={path}"
          | some md =>
            match mctx.getExprAssignmentCore? id with
            | some value =>
              e6ImageClosureBump r 19
              if value.hasLevelMVar then e6ImageClosureBump r 26
              stack := (value, depth + 1, e6ImageClosureClip 256 (path ++ ".assignment"),
                near, md.lctx, raw) :: stack
            | none =>
              if (mctx.getDelayedMVarAssignmentCore? id).isSome then
                e6ImageClosureBump r 22
                emit s!"E6_IMAGE_CLOSURE_BOUNDARY kind=delayedOnly raw={raw} owner={scope} depth={depth} path={path}"
              else
                e6ImageClosureBump r 23
                emit s!"E6_IMAGE_CLOSURE_BOUNDARY kind=unassigned raw={raw} owner={scope} depth={depth} path={path}"
      | .app f a =>
        stack := child f ".fn" near :: child a ".arg" near :: stack
      | .lam n t b _ | .forallE n t b _ =>
        let name ← e6ImageClosureName r n
        if near.length >= 12 then e6ImageClosureFlag r 11
        let ns := (name :: near).take 12
        stack := child t ".domain" near :: child b ".body" ns :: stack
      | .letE n t v b _ =>
        let name ← e6ImageClosureName r n
        if near.length >= 12 then e6ImageClosureFlag r 11
        let ns := (name :: near).take 12
        stack := child t ".letType" near :: child v ".letValue" near ::
          child b ".letBody" ns :: stack
      | .mdata _ b => stack := child b ".mdata" near :: stack
      | .proj _ _ b => stack := child b ".proj" near :: stack
      | .bvar _ | .sort _ | .const _ _ | .lit _ => pure ()
  let nodeCut := !stack.isEmpty
  if nodeCut then e6ImageClosureFlag r 5
  let c ← r.get
  let ordinaryGraphWalkComplete := !nodeCut && !depthCut && c[21]! == 0 &&
    c[22]! == 0 && c[23]! == 0 && c[24]! == 0
  e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_ROOT root={label} owner={owner} fuel={fuel} used={used} pruned={pruned} pending={stack.length} missingOwner={missingOwner} hasFVar={root.hasFVar} hasExprMVar={root.hasExprMVar} hasLevelMVar={root.hasLevelMVar} ordinaryGraphWalkComplete={ordinaryGraphWalkComplete} nodeCut={nodeCut} depthCut={depthCut} closureCertified=false"

private def e6ImageClosureCapture (lctx : LocalContext) (mctx : MetavarContext)
    (savedGoal : MVarId) : IO Unit := do
  let r ← IO.mkRef (Array.replicate 27 (0 : Nat))
  let mut locals := 0
  let mut mapped := 0
  let mut row : List String := []
  for d in lctx do
    if locals >= 256 then
      e6ImageClosureFlag r 4
      break
    locals := locals + 1
    if mapped < 64 then
      let raw ← e6ImageClosureName r d.fvarId.name
      let user ← e6ImageClosureName r d.userName
      if raw.length > 20 || user.length > 20 then e6ImageClosureFlag r 10
      row := row ++ [e6ImageClosureClip 20 raw ++ "=" ++ e6ImageClosureClip 20 user]
      mapped := mapped + 1
      if row.length == 22 then
        e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_LOCAL_MAP entries={String.intercalate ";" row}"
        row := []
  if !row.isEmpty then
    e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_LOCAL_MAP entries={String.intercalate ";" row}"
  let owner ← e6ImageClosureName r savedGoal.name
  let c ← r.get
  let mapCut := locals > mapped || c[4]! != 0
  e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_CONTEXT phase=after_checked_exact savedGoal={owner} inspected={locals} mapped={mapped} mapCut={mapCut} localCut={c[4]!} ownerContext=saved_main_goal"
  -- Charge this root ID against the same 32-ID budget; seed visited in the walker.
  e6ImageClosureBump r 18
  match mctx.findDecl? savedGoal with
  | none =>
    e6ImageClosureBump r 24
    e6ImageClosureBump r 14
    e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_ROOT root=mainGoal.assignment owner={owner} unavailable=true kind=missingDecl closureCertified=false"
  | some _ =>
    match mctx.getExprAssignmentCore? savedGoal with
    | some value =>
      e6ImageClosureBump r 19
      if value.hasLevelMVar then e6ImageClosureBump r 26
      e6ImageClosureRoot r lctx mctx savedGoal "mainGoal.assignment" owner value 4096
    | none =>
      e6ImageClosureBump r 14
      if (mctx.getDelayedMVarAssignmentCore? savedGoal).isSome then
        e6ImageClosureBump r 22
        e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_ROOT root=mainGoal.assignment owner={owner} unavailable=true kind=delayedOnly closureCertified=false"
      else
        e6ImageClosureBump r 23
        e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_ROOT root=mainGoal.assignment owner={owner} unavailable=true kind=unassigned closureCertified=false"
  let c ← r.get
  e6ImageClosureLine r s!"E6_IMAGE_CLOSURE_SUMMARY pops={c[0]!} missingOwner={c[1]!} printedEvents={c[2]!} linesBeforeSummary={c[3]!} localCut={c[4]!} nodeCut={c[5]!} depthCut={c[6]!} eventCut={c[7]!} textCut={c[8]!} pathCut={c[9]!} nameCut={c[10]!} nearCut={c[11]!} mvarRoots={c[12]!} levelRoots={c[13]!} unavailableRoots={c[14]!} scannedRoots={c[15]!} knownOwnerFVars={c[16]!} pruned={c[17]!} lookedUpMVars={c[18]!} expandedAssignments={c[19]!} repeatedEdges={c[20]!} mvarCut={c[21]!} delayedOnly={c[22]!} unassigned={c[23]!} missingDecl={c[24]!} missingGoal={c[25]!} assignedLevelValues={c[26]!} finalDeclarationClosureCertified=false"

elab "e6_image_closure_exact " t:term : tactic => do
  let savedGoal ← getMainGoal
  let savedOwner ← savedGoal.getDecl
  liftM (m := IO) do
    IO.eprintln "E6_IMAGE_CLOSURE_PHASE before_checked_exact=true closureCertified=false"
    (← IO.getStderr).flush
  closeMainGoalUsing `exact fun target _ => do
    let value ← elabTermEnsuringType t target
    liftM (m := IO) do
      IO.eprintln "E6_IMAGE_CLOSURE_PHASE term_returned_before_checked_assignment=true closureCertified=false"
      (← IO.getStderr).flush
    return value
  -- Reached only if the normal checked close returned; no catch or second check.
  let mctx ← getMCtx
  liftM (m := IO) (e6ImageClosureCapture savedOwner.lctx mctx savedGoal)

end ClosureDiagnostic

open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeImageNormalizerR8 GroupSchemeInnerEndR12
open E6O7GammaFixedLangRootR44

private abbrev primeBaseChange (k : Type) [Field k] [Algebra (ZMod 2) k] :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) k)))).mapGrp

-- Bourbaki D4 nodes 2,3,4,5 have zero-based E6 indices 1,2,3,4.
private abbrev d4Node : Fin 4 → Fin 6 := ![1,2,3,4]

private theorem original_v2_zero_pairings :
    ∀ i : Fin 4, E6TwistedAntiOriginalCoordinatesR52.cartan.mulVec
      E6TwistedAntiOriginalCoordinatesR52.v2 (d4Node i) = 0 := by
  intro i
  rw [E6TwistedAntiOriginalCoordinatesR52.original_parameter_pairings.1]
  fin_cases i <;> rfl

private theorem multiplication_equivariant
    (k : Type) [Field k]
    (G B T : Grp (Over (Spec (CommRingCat.of k))))
    (jB : B ⟶ G) (jT : T ⟶ G) (m : B ⨯ T ⟶ G)
    (hm : m.hom.hom =
      ((prod.fst : B ⨯ T ⟶ B).hom.hom ≫ jB.hom.hom) *
      ((prod.snd : B ⨯ T ⟶ T).hom.hom ≫ jT.hom.hom))
    (a : Aut G) (aT : Aut T)
    (hB : jB ≫ a.hom = jB) (hT : jT ≫ a.hom = aT.hom ≫ jT) :
    m ≫ a.hom = (prod.mapIso (Iso.refl B) aT).hom ≫ m := by
  let aP := prod.mapIso (Iso.refl B) aT
  have hb : jB.hom.hom ≫ a.hom.hom.hom = jB.hom.hom :=
    congrArg (fun f : B ⟶ G => f.hom.hom) hB
  have ht : jT.hom.hom ≫ a.hom.hom.hom = aT.hom.hom.hom ≫ jT.hom.hom :=
    congrArg (fun f : T ⟶ G => f.hom.hom) hT
  have hpB : aP.hom.hom.hom ≫ (prod.fst : B ⨯ T ⟶ B).hom.hom =
      (prod.fst : B ⨯ T ⟶ B).hom.hom := by
    have h : aP.hom ≫ (prod.fst : B ⨯ T ⟶ B) = prod.fst :=
      (prod.map_fst (𝟙 B) aT.hom).trans (Category.comp_id _)
    exact congrArg (fun f : B ⨯ T ⟶ B => f.hom.hom) h
  have hpT : aP.hom.hom.hom ≫ (prod.snd : B ⨯ T ⟶ T).hom.hom =
      (prod.snd : B ⨯ T ⟶ T).hom.hom ≫ aT.hom.hom.hom := by
    exact congrArg (fun f : B ⨯ T ⟶ T => f.hom.hom)
      (prod.map_snd (𝟙 B) aT.hom)
  apply Grp.hom_ext
  change m.hom.hom ≫ a.hom.hom.hom = aP.hom.hom.hom ≫ m.hom.hom
  calc
    m.hom.hom ≫ a.hom.hom.hom =
        ((prod.fst : B ⨯ T ⟶ B).hom.hom ≫ (jB.hom.hom ≫ a.hom.hom.hom)) *
        ((prod.snd : B ⨯ T ⟶ T).hom.hom ≫ (jT.hom.hom ≫ a.hom.hom.hom)) := by
      rw [hm, MonObj.mul_comp]
      simp only [Category.assoc]
    _ = ((prod.fst : B ⨯ T ⟶ B).hom.hom ≫ jB.hom.hom) *
        ((prod.snd : B ⨯ T ⟶ T).hom.hom ≫ (aT.hom.hom.hom ≫ jT.hom.hom)) := by
      rw [hb, ht]
    _ = (aP.hom.hom.hom ≫ (prod.fst : B ⨯ T ⟶ B).hom.hom) ≫ jB.hom.hom *
        ((aP.hom.hom.hom ≫ (prod.snd : B ⨯ T ⟶ T).hom.hom) ≫ jT.hom.hom) := by
      rw [hpB, hpT]
      simp only [Category.assoc]
    _ = aP.hom.hom.hom ≫ m.hom.hom := by
      rw [hm, MonObj.comp_mul]
      simp only [Category.assoc]

private theorem image_points_join
    (k : Type) [Field k]
    (G B T I : Grp (Over (Spec (CommRingCat.of k))))
    (jB : B ⟶ G) (jT : T ⟶ G) (m : B ⨯ T ⟶ G) (jI : I ⟶ G)
    (hm : m.hom.hom =
      ((prod.fst : B ⨯ T ⟶ B).hom.hom ≫ jB.hom.hom) *
      ((prod.snd : B ⨯ T ⟶ T).hom.hom ≫ jT.hom.hom))
    (q : B ⨯ T ⟶ I) (hq : q ≫ jI = m)
    (hlift : ∀ z : base k ⟶ I.X, ∃ y : base k ⟶ (B ⨯ T).X,
      y ≫ m.hom.hom = z ≫ jI.hom.hom) :
    (points k G I jI).range = (points k G B jB).range ⊔ (points k G T jT).range := by
  letI : HasLimitsOfShape (Discrete WalkingPair) (Over (Spec (CommRingCat.of k))) :=
    inferInstance
  letI : CreatesLimitsOfShape (Discrete WalkingPair)
      (Grp.forget (Over (Spec (CommRingCat.of k)))) := inferInstance
  letI : PreservesLimitsOfShape (Discrete WalkingPair)
      (Grp.forget (Over (Spec (CommRingCat.of k)))) :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape _
  letI : PreservesLimit (pair B T) (Grp.forget (Over (Spec (CommRingCat.of k)))) :=
    inferInstance
  let pairPoint (b : base k ⟶ B.X) (t : base k ⟶ T.X) :
      base k ⟶ (B ⨯ T).X :=
    prod.lift b t ≫
      (PreservesLimitPair.iso (Grp.forget (Over (Spec (CommRingCat.of k)))) B T).inv
  have hpairB (b : base k ⟶ B.X) (t : base k ⟶ T.X) :
      pairPoint b t ≫ (prod.fst : B ⨯ T ⟶ B).hom.hom = b := by
    dsimp only [pairPoint]
    exact (Category.assoc (prod.lift b t)
      (PreservesLimitPair.iso (Grp.forget (Over (Spec (CommRingCat.of k)))) B T).inv
      (prod.fst : B ⨯ T ⟶ B).hom.hom).trans
      ((congrArg (fun q => prod.lift b t ≫ q)
        (PreservesLimitPair.iso_inv_fst
          (Grp.forget (Over (Spec (CommRingCat.of k)))) B T)).trans (prod.lift_fst b t))
  have hpairT (b : base k ⟶ B.X) (t : base k ⟶ T.X) :
      pairPoint b t ≫ (prod.snd : B ⨯ T ⟶ T).hom.hom = t := by
    dsimp only [pairPoint]
    exact (Category.assoc (prod.lift b t)
      (PreservesLimitPair.iso (Grp.forget (Over (Spec (CommRingCat.of k)))) B T).inv
      (prod.snd : B ⨯ T ⟶ T).hom.hom).trans
      ((congrArg (fun q => prod.lift b t ≫ q)
        (PreservesLimitPair.iso_inv_snd
          (Grp.forget (Over (Spec (CommRingCat.of k)))) B T)).trans (prod.lift_snd b t))
  have hmul (y : base k ⟶ (B ⨯ T).X) :
      points k G (B ⨯ T) m y =
        points k G B jB (y ≫ (prod.fst : B ⨯ T ⟶ B).hom.hom) *
        points k G T jT (y ≫ (prod.snd : B ⨯ T ⟶ T).hom.hom) := by
    change y ≫ m.hom.hom =
      ((y ≫ (prod.fst : B ⨯ T ⟶ B).hom.hom) ≫ jB.hom.hom) *
      ((y ≫ (prod.snd : B ⨯ T ⟶ T).hom.hom) ≫ jT.hom.hom)
    rw [hm, MonObj.comp_mul]
    simp only [Category.assoc]
  have himage (y : base k ⟶ (B ⨯ T).X) :
      points k G (B ⨯ T) m y ∈ (points k G I jI).range := by
    refine ⟨y ≫ q.hom.hom, ?_⟩
    change (y ≫ q.hom.hom) ≫ jI.hom.hom = y ≫ m.hom.hom
    exact (Category.assoc y q.hom.hom jI.hom.hom).trans
      (congrArg (fun f : B ⨯ T ⟶ G => y ≫ f.hom.hom) hq)
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hlift x
    change points k G (B ⨯ T) m y = points k G I jI x at hy
    rw [← hy, hmul]
    exact ((points k G B jB).range ⊔ (points k G T jT).range).mul_mem
      ((show (points k G B jB).range ≤
        (points k G B jB).range ⊔ (points k G T jT).range from le_sup_left)
        (show points k G B jB _ ∈ (points k G B jB).range from ⟨_, rfl⟩))
      ((show (points k G T jT).range ≤
        (points k G B jB).range ⊔ (points k G T jT).range from le_sup_right)
        (show points k G T jT _ ∈ (points k G T jT).range from ⟨_, rfl⟩))
  · apply sup_le
    · rintro z ⟨b, rfl⟩
      have h := himage (pairPoint b 1)
      rw [hmul, hpairB, hpairT, map_one, mul_one] at h
      exact h
    · rintro z ⟨t, rfl⟩
      have h := himage (pairPoint 1 t)
      rw [hmul, hpairB, hpairT, map_one, one_mul] at h
      exact h

private theorem prime_model_domain
    (k : Type) [Field k] [Algebra (ZMod 2) k]
    (BG2 : Grp (Over (Spec (CommRingCat.of (ZMod 2))))) (F_BG2 : End BG2)
    (hGeomFiniteType : LocallyOfFiniteType ((primeBaseChange k).obj BG2).X.hom)
    (hGeomCompact : QuasiCompact ((primeBaseChange k).obj BG2).X.hom)
    (hGeomSeparated : IsClosedImmersion
      (pullback.diagonal ((primeBaseChange k).obj BG2).X.hom))
    (hGeomReduced : AlgebraicGeometry.IsReduced ((primeBaseChange k).obj BG2).X.left)
    (hGeomConnected : ConnectedSpace ((primeBaseChange k).obj BG2).X.left)
    (hPrimeFiniteType : LocallyOfFiniteType BG2.X.hom)
    (hPrimeCompact : QuasiCompact BG2.X.hom)
    (hPrimeSeparated : IsClosedImmersion (pullback.diagonal BG2.X.hom))
    (hFrobenius : ∀ (A : CommAlgCat (ZMod 2))
      (x : (algSpec (CommRingCat.of (ZMod 2))).obj (op A) ⟶ BG2.X),
      x ≫ F_BG2.hom.hom = (algSpec (CommRingCat.of (ZMod 2))).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom (ZMod 2) A)).op ≫ x) :
    (primeBaseChange k).map F_BG2 =
      (Iso.refl ((primeBaseChange k).obj BG2)).inv ≫
        (primeBaseChange k).map (F_BG2 ^ 1) ≫
          (Iso.refl ((primeBaseChange k).obj BG2)).hom ∧
    FiniteModelSteinbergR11.Domain (ZMod 2) k
      ((primeBaseChange k).obj BG2) ((primeBaseChange k).map F_BG2) := by
  have hcertificate : (primeBaseChange k).map F_BG2 =
      (Iso.refl ((primeBaseChange k).obj BG2)).inv ≫
        (primeBaseChange k).map (F_BG2 ^ 1) ≫
          (Iso.refl ((primeBaseChange k).obj BG2)).hom := by
    change (primeBaseChange k).map F_BG2 =
      (𝟙 ((primeBaseChange k).obj BG2)) ≫ (primeBaseChange k).map (F_BG2 ^ 1) ≫
        (𝟙 ((primeBaseChange k).obj BG2))
    exact ((Category.id_comp
      ((primeBaseChange k).map (F_BG2 ^ 1) ≫ (𝟙 ((primeBaseChange k).obj BG2)))).trans
      ((congrArg (fun q : End BG2 =>
        (primeBaseChange k).map q ≫ (𝟙 ((primeBaseChange k).obj BG2)))
          (pow_one F_BG2)).trans
        (Category.comp_id ((primeBaseChange k).map F_BG2)))).symm
  refine ⟨hcertificate, ?_⟩
  refine ⟨hGeomFiniteType, hGeomCompact, hGeomSeparated, hGeomReduced, hGeomConnected,
    BG2, F_BG2, Iso.refl ((primeBaseChange k).obj BG2), hPrimeFiniteType,
    hPrimeCompact, hPrimeSeparated, hFrobenius, 1, 1, by decide, by decide, ?_⟩
  simpa only [pow_one] using hcertificate

set_option cleanup.letToHave false in
/-- The literal original v2 multiplication image supplies the pre-Lang
positive domain and the SAME point-subgroup join, from precise cited models. -/
theorem original_prime_image_positive_domain
    (k : Type) [Field k] [CharP k 2] [Algebra (ZMod 2) k] [IsAlgClosed k]
    (G2 B02 Gm2 BG2 : Grp (Over (Spec (CommRingCat.of (ZMod 2)))))
    (G Mfixed : Grp (Over (Spec (CommRingCat.of k))))
    (eG : (primeBaseChange k).obj G2 ≅ G)
    (jB2 : B02 ⟶ G2)
    (cocharacter : E6TwistedAntiOriginalCoordinatesR52.Vec → (Gm2 ⟶ G2))
    (invGm2 : Aut Gm2)
    (hNeg : ∀ v, cocharacter (-v) = invGm2.hom ≫ cocharacter v)
    (j2 : BG2 ⟶ G2) (F_G2 : End G2) (F_BG2 : End BG2)
    (hPrimeNatural : j2 ≫ F_G2 = F_BG2 ≫ j2)
    (phiAlg : End G)
    (hphi : eG.hom ≫ phiAlg = (primeBaseChange k).map F_G2 ≫ eG.hom)
    (iM : Mfixed ⟶ G) (w : base k ⟶ Mfixed.X)
    (n : base k ⟶ G.X) (hpoint : points k G Mfixed iM w = n)
    (hn : n ^ 2 = 1) (hFn : pointEnd k phiAlg n = n)
    (B0 Tminus : Subgroup (base k ⟶ G.X)) (f : ℕ) (hf : 0 < f) :
  let BC := primeBaseChange k;
  let B := BC.obj B02;
  let T := BC.obj Gm2;
  let BG := BC.obj BG2;
  let jB : B ⟶ G := BC.map jB2 ≫ eG.hom;
  let C : E6TwistedAntiOriginalCoordinatesR52.Vec → (T ⟶ G) :=
    fun v => BC.map (cocharacter v) ≫ eG.hom;
  let jBG : ((primeBaseChange k).obj BG2 ⟶ G) := BC.map j2 ≫ eG.hom;
  let FBG : End BG := BC.map F_BG2;
  ∀ (V : Grp (Over (Spec (CommRingCat.of k))))
    (iB : B ⟶ V) (iV : V ⟶ G) (gammaV : Aut V)
    (hBfactor : jB = iB ≫ iV)
    (hFolded : iB ≫ gammaV.hom = iB)
    (hConjV : iV ≫ (innerIso k G n).hom = gammaV.hom ≫ iV)
    (hPinned : ∀ v, C v ≫ (innerIso k G n).hom =
      C (-E6TwistedAntiOriginalCoordinatesR52.gamma v))
    (multiplication : ∀ v : E6TwistedAntiOriginalCoordinatesR52.Vec,
      (∀ i : Fin 4, E6TwistedAntiOriginalCoordinatesR52.cartan.mulVec v (d4Node i) = 0) →
      (B ⨯ T ⟶ G))
    (hMultiplication : ∀ v hv, (multiplication v hv).hom.hom =
      ((prod.fst : B ⨯ T ⟶ B).hom.hom ≫ jB.hom.hom) *
      ((prod.snd : B ⨯ T ⟶ T).hom.hom ≫ (C v).hom.hom)),
    let m : ((primeBaseChange k).obj B02 ⨯ (primeBaseChange k).obj Gm2 ⟶ G) :=
      multiplication E6TwistedAntiOriginalCoordinatesR52.v2 original_v2_zero_pairings;
    ∀ (hClosed : IsClosedImmersion (((primeBaseChange k).map j2 ≫ eG.hom).hom.hom.left))
    (hImage : m.hom.hom.left.ker = ((primeBaseChange k).map j2 ≫ eG.hom).hom.hom.left.ker)
    (hPointLift : ∀ z : base k ⟶ ((primeBaseChange k).obj BG2).X, ∃ y : base k ⟶ (((primeBaseChange k).obj B02) ⨯ ((primeBaseChange k).obj Gm2)).X,
      y ≫ m.hom.hom = z ≫ ((primeBaseChange k).map j2 ≫ eG.hom).hom.hom)
    (hB0 : (points k G ((primeBaseChange k).obj B02) ((primeBaseChange k).map jB2 ≫ eG.hom)).range = B0)
    (hTminus : (points k G ((primeBaseChange k).obj Gm2) ((primeBaseChange k).map (cocharacter E6TwistedAntiOriginalCoordinatesR52.v2) ≫ eG.hom)).range = Tminus)
    (hGeomFiniteType : LocallyOfFiniteType ((primeBaseChange k).obj BG2).X.hom)
    (hGeomCompact : QuasiCompact ((primeBaseChange k).obj BG2).X.hom)
    (hGeomSeparated : IsClosedImmersion (pullback.diagonal ((primeBaseChange k).obj BG2).X.hom))
    (hGeomReduced : AlgebraicGeometry.IsReduced ((primeBaseChange k).obj BG2).X.left)
    (hGeomConnected : ConnectedSpace ((primeBaseChange k).obj BG2).X.left)
    (hPrimeFiniteType : LocallyOfFiniteType BG2.X.hom)
    (hPrimeCompact : QuasiCompact BG2.X.hom)
    (hPrimeSeparated : IsClosedImmersion (pullback.diagonal BG2.X.hom))
    (hFrobenius : ∀ (A : CommAlgCat (ZMod 2))
      (x : (algSpec (CommRingCat.of (ZMod 2))).obj (op A) ⟶ BG2.X),
      x ≫ F_BG2.hom.hom = (algSpec (CommRingCat.of (ZMod 2))).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom (ZMod 2) A)).op ≫ x),
    ∃ psiBG : End ((primeBaseChange k).obj BG2),
      ((primeBaseChange k).map F_BG2) = (Iso.refl ((primeBaseChange k).obj BG2)).inv ≫ (primeBaseChange k).map (F_BG2 ^ 1) ≫ (Iso.refl ((primeBaseChange k).obj BG2)).hom ∧
      FiniteModelSteinbergR11.Domain (ZMod 2) k ((primeBaseChange k).obj BG2) ((primeBaseChange k).map F_BG2) ∧
      ((primeBaseChange k).map j2 ≫ eG.hom) ≫ phiAlg = ((primeBaseChange k).map F_BG2) ≫ ((primeBaseChange k).map j2 ≫ eG.hom) ∧
      ((primeBaseChange k).map j2 ≫ eG.hom) ≫ (innerEnd k G (points k G Mfixed iM w) * phiAlg) = psiBG ≫ ((primeBaseChange k).map j2 ≫ eG.hom) ∧
      (points k G ((primeBaseChange k).obj BG2) ((primeBaseChange k).map j2 ≫ eG.hom)).range = B0 ⊔ Tminus ∧
      (points k G Mfixed iM w) ^ 2 = 1 ∧
      pointEnd k phiAlg (points k G Mfixed iM w) = points k G Mfixed iM w ∧
      (innerEnd k G (points k G Mfixed iM w) * phiAlg) ^ 2 = phiAlg ^ 2 ∧
      psiBG ^ 2 = (CategoryTheory.End.of ((primeBaseChange k).map F_BG2)) ^ 2 ∧
      FiniteModelSteinbergR11.Domain (ZMod 2) k ((primeBaseChange k).obj BG2) (psiBG ^ f) ∧
      ((primeBaseChange k).map j2 ≫ eG.hom) ≫ (innerEnd k G (points k G Mfixed iM w) * phiAlg) ^ f =
        (psiBG ^ f) ≫ ((primeBaseChange k).map j2 ≫ eG.hom) := by
  e6_image_closure_exact (by
    intro BC B T BG jB C jBG FBG
    intro V iB iV gammaV hBfactor hFolded hConjV hPinned multiplication hMultiplication m hClosed hImage
    intro hPointLift hB0 hTminus hGeomFiniteType hGeomCompact hGeomSeparated
    intro hGeomReduced hGeomConnected hPrimeFiniteType hPrimeCompact hPrimeSeparated hFrobenius
    have hMult : m.hom.hom =
        ((prod.fst : B ⨯ T ⟶ B).hom.hom ≫ jB.hom.hom) *
        ((prod.snd : B ⨯ T ⟶ T).hom.hom ≫
          (C E6TwistedAntiOriginalCoordinatesR52.v2).hom.hom) :=
      hMultiplication E6TwistedAntiOriginalCoordinatesR52.v2 original_v2_zero_pairings
    let aT : Aut T := BC.mapIso invGm2
    have hB : jB ≫ (innerIso k G n).hom = jB := by
      rw [hBfactor, Category.assoc, hConjV, ← Category.assoc, hFolded]
    have hT : C E6TwistedAntiOriginalCoordinatesR52.v2 ≫ (innerIso k G n).hom =
        aT.hom ≫ C E6TwistedAntiOriginalCoordinatesR52.v2 := by
      calc
        C E6TwistedAntiOriginalCoordinatesR52.v2 ≫ (innerIso k G n).hom =
            C (-E6TwistedAntiOriginalCoordinatesR52.gamma E6TwistedAntiOriginalCoordinatesR52.v2) :=
          hPinned _
        _ = C (-E6TwistedAntiOriginalCoordinatesR52.v2) :=
          congrArg (fun v => C (-v)) E6TwistedAntiOriginalCoordinatesR52.original_gamma_parameters.1
        _ = aT.hom ≫ C E6TwistedAntiOriginalCoordinatesR52.v2 := by
          dsimp only [C, aT]
          rw [hNeg, BC.map_comp, Category.assoc]
          rfl
    let aP := prod.mapIso (Iso.refl B) aT
    have hEquivariant : m ≫ (innerIso k G n).hom = aP.hom ≫ m :=
      multiplication_equivariant k G B T jB (C E6TwistedAntiOriginalCoordinatesR52.v2)
        m hMult (innerIso k G n) aT hB hT
    letI := hClosed
    letI : Mono jBG := GroupSchemeImageAutomorphismR8.inclusion_mono k jBG
    let cBG : Aut BG := GroupSchemeImageAutomorphismR8.automorphism k m jBG hImage
      (innerIso k G n) aP hEquivariant
    have hConj : cBG.hom ≫ jBG = jBG ≫ (innerIso k G n).hom :=
      GroupSchemeImageAutomorphismR8.automorphism_square k m jBG hImage
        (innerIso k G n) aP hEquivariant
    have hBGF : jBG ≫ phiAlg = FBG ≫ jBG := by
      dsimp only [jBG, FBG]
      rw [Category.assoc, hphi, ← Category.assoc, ← BC.map_comp,
        hPrimeNatural, BC.map_comp, Category.assoc]
    let psiBG : End BG := FBG ≫ cBG.hom
    have hPsi : jBG ≫ (innerEnd k G n * phiAlg) = psiBG ≫ jBG := by
      change jBG ≫ (phiAlg ≫ (innerIso k G n).hom) = (FBG ≫ cBG.hom) ≫ jBG
      rw [← Category.assoc, hBGF, Category.assoc, ← hConj, ← Category.assoc]
    let qImage := ClosedGroupSchemeFactorR8.lift k jBG m hClosed hImage.ge
    have hqImage : qImage ≫ jBG = m :=
      ClosedGroupSchemeFactorR8.lift_fac k jBG m hClosed hImage.ge
    have hBimage : (points k G BG jBG).range = B0 ⊔ Tminus := by
      have h := image_points_join k G B T BG jB (C E6TwistedAntiOriginalCoordinatesR52.v2)
        m jBG hMult qImage hqImage hPointLift
      rwa [hB0, hTminus] at h
    have hPrimePair :
        FBG = (Iso.refl BG).inv ≫ BC.map (F_BG2 ^ 1) ≫ (Iso.refl BG).hom ∧
        FiniteModelSteinbergR11.Domain (ZMod 2) k BG FBG :=
      prime_model_domain k BG2 F_BG2
        hGeomFiniteType hGeomCompact hGeomSeparated hGeomReduced hGeomConnected
        hPrimeFiniteType hPrimeCompact hPrimeSeparated hFrobenius
    have hcertificate : FBG =
        (Iso.refl BG).inv ≫ BC.map (F_BG2 ^ 1) ≫ (Iso.refl BG).hom := hPrimePair.1
    have hPrime : FiniteModelSteinbergR11.Domain (ZMod 2) k BG FBG := hPrimePair.2
    have hnActual : (points k G Mfixed iM w) ^ 2 = 1 := by rw [hpoint]; exact hn
    have hFnActual : pointEnd k phiAlg (points k G Mfixed iM w) =
        points k G Mfixed iM w := by rw [hpoint]; exact hFn
    have hPsiActual : jBG ≫ (innerEnd k G (points k G Mfixed iM w) * phiAlg) = psiBG ≫ jBG := by
      rw [hpoint]
      exact hPsi
    have hFinal := E6PreConjugationPositiveDomainR66.original_positive_domain k G BG jBG phiAlg
        (points k G Mfixed iM w) hnActual hFnActual FBG psiBG hBGF hPsiActual
        (ZMod 2) hPrime f hf
    exact Exists.intro (p := fun psiBG : End BG =>
        FBG = (Iso.refl BG).inv ≫ BC.map (F_BG2 ^ 1) ≫ (Iso.refl BG).hom ∧
        FiniteModelSteinbergR11.Domain (ZMod 2) k BG FBG ∧
        jBG ≫ phiAlg = FBG ≫ jBG ∧
        jBG ≫ (innerEnd k G (points k G Mfixed iM w) * phiAlg) = psiBG ≫ jBG ∧
        (points k G BG jBG).range = B0 ⊔ Tminus ∧
        (points k G Mfixed iM w) ^ 2 = 1 ∧
        pointEnd k phiAlg (points k G Mfixed iM w) = points k G Mfixed iM w ∧
        (innerEnd k G (points k G Mfixed iM w) * phiAlg) ^ 2 = phiAlg ^ 2 ∧
        psiBG ^ 2 = FBG ^ 2 ∧
        FiniteModelSteinbergR11.Domain (ZMod 2) k BG (psiBG ^ f) ∧
        jBG ≫ (innerEnd k G (points k G Mfixed iM w) * phiAlg) ^ f =
          (psiBG ^ f) ≫ jBG) psiBG (And.intro hcertificate (And.intro hPrime
      (And.intro hBGF (And.intro hPsiActual (And.intro hBimage
        (And.intro hnActual (And.intro hFnActual (And.intro hFinal.1
          (And.intro hFinal.2.1 (And.intro hFinal.2.2.1 hFinal.2.2.2))))))))))
  )

-- Constructor-only tags; no recursive printing or local-context lookup.
private def e6ImageStoredTypeShallowTag (e : Lean.Expr) : String × Bool :=
  let raw := match e with
    | .const name _ => "const:" ++ name.toString
    | .fvar id => "fvar:" ++ id.name.toString
    | .bvar index => "bvar:" ++ toString index
    | .mvar id => "mvar:" ++ id.name.toString
    | .sort _ => "sort"
    | .app _ _ => "app"
    | .lam _ _ _ _ => "lam"
    | .forallE _ _ _ _ => "forall"
    | .letE _ _ _ _ _ => "let"
    | .lit _ => "lit"
    | .mdata _ _ => "mdata"
    | .proj _ _ _ => "proj"
  (e6ImageClosureClip 64 raw, decide (raw.length > 64))

-- At most eight raw application-left edges, with shallow tags for those arguments.
private def e6ImageStoredTypeAppDetail (site : String) (root : Lean.Expr) : String := Id.run do
  let mut cursor := root
  let mut steps := 0
  let mut args : Array String := #[]
  let mut nameCut := false
  let mut walking := true
  while walking && steps < 8 do
    match cursor with
    | .app fn arg =>
      let (tag, clipped) := e6ImageStoredTypeShallowTag arg
      args := args.push tag
      nameCut := nameCut || clipped
      cursor := fn
      steps := steps + 1
    | _ => walking := false
  let arityExact := match cursor with
    | .app _ _ => false
    | _ => true
  let (headTag, headCut) := e6ImageStoredTypeShallowTag cursor
  nameCut := nameCut || headCut
  let raw := s!"E6_IMAGE_TYPE_APP_DETAIL site={site} spineEdges={steps} spineLimit=8 arity={args.size} arityExact={arityExact} head={headTag} argsLeftToRight={String.intercalate "|" args.toList.reverse} nameCut={nameCut}"
  return e6ImageClosureClip 1400 raw ++
    s!" textCut={decide (raw.length > 1400)} closureCertified=false"

-- A single raw stored-TYPE witness path, not an owner or closure certificate.
-- At most 256 constructor edges; only one hasFVar-positive child is followed.
private def e6ImageStoredTypeFirstFVar (root : Lean.Expr) : Array String := Id.run do
  let mut cursor := root
  let mut edges := 0
  let mut path := ""
  let mut near : Array String := #[]
  let mut nearCut := false
  let mut nameCut := false
  let mut rawId := ""
  let mut idCut := false
  let mut status := if root.hasFVar then "searching" else "no_fvar_flag"
  let mut typeCaptured := false
  let mut typeDetails : Array String := #[]
  while status == "searching" do
    match cursor with
    | .fvar id =>
      let raw := id.name.toString
      idCut := raw.length > 128
      rawId := e6ImageClosureClip 128 raw
      status := "found"
    | _ =>
      if edges >= 256 then
        status := "edge_cap"
      else
        let next : Option (Lean.Expr × String × Option Lean.Name) :=
          match cursor with
          | .app fn arg =>
            if fn.hasFVar then some (fn, "f", none)
            else if arg.hasFVar then some (arg, "a", none) else none
          | .forallE name domain body _ =>
            if domain.hasFVar then some (domain, "D", some name)
            else if body.hasFVar then some (body, "B", some name) else none
          | .lam name domain body _ =>
            if domain.hasFVar then some (domain, "d", some name)
            else if body.hasFVar then some (body, "b", some name) else none
          | .letE name type value body _ =>
            if type.hasFVar then some (type, "T", some name)
            else if value.hasFVar then some (value, "V", some name)
            else if body.hasFVar then some (body, "U", some name) else none
          | .mdata _ body =>
            if body.hasFVar then some (body, "m", none) else none
          | .proj _ _ body =>
            if body.hasFVar then some (body, "p", none) else none
          | _ => none
        match next with
        | none => status := "flag_boundary"
        | some (child, edge, binderName) =>
          if !typeCaptured && edge == "T" then
            typeCaptured := true
            typeDetails := #[e6ImageStoredTypeAppDetail ("letType path=" ++ path ++ edge) child]
            match child with
            | .app (.app _ sourceArg) _ =>
              typeDetails := typeDetails.push
                (e6ImageStoredTypeAppDetail ("letType.fa path=" ++ path ++ edge ++ "fa") sourceArg)
            | _ =>
              typeDetails := typeDetails.push
                "E6_IMAGE_TYPE_APP_DETAIL site=letType.fa available=false reason=not_two_raw_apps closureCertified=false"
          match binderName with
          | none => pure ()
          | some name =>
            let raw := name.toString
            nameCut := nameCut || raw.length > 64
            near := near.push (edge ++ ":" ++ e6ImageClosureClip 64 raw)
            if near.size > 12 then
              near := near.extract 1 near.size
              nearCut := true
          cursor := child
          path := path ++ edge
          edges := edges + 1
  let witness := s!"E6_IMAGE_TYPE_FVAR_WITNESS status={status} rawId={rawId} idCut={idCut} path={path} edges={edges} near={String.intercalate "|" near.toList} owner=unavailable_from_serialized_type"
  let textCut := decide (witness.length > 1536)
  let summary := s!"E6_IMAGE_TYPE_FVAR_SUMMARY rootHasFVar={root.hasFVar} rootHasExprMVar={root.hasExprMVar} rootHasLevelMVar={root.hasLevelMVar} status={status} edges={edges} edgeLimit=256 nearLimit=12 nearCut={nearCut} nameCut={nameCut} textCut={textCut} witnessPathComplete={status == "found"} allFVarsEnumerated=false closureCertified=false"
  return #[e6ImageClosureClip 1536 witness, summary] ++ typeDetails

-- Read-only diagnostic after declaration processing; never a proof certificate.
run_cmd do
  let environment ← Lean.getEnv
  match environment.find? `Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain with
  | none =>
    Lean.logInfo "E6_IMAGE_POST_DECL present=false kind=unavailable valuePresent=false typeFlags=unavailable valueFlags=unavailable closureCertified=false"
  | some info =>
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    let value := info.value? (allowOpaque := true)
    let valueFlags := match value with
      | none => "valueFlags=unavailable"
      | some v => s!"valueSorry={v.hasSorry} valueSynthetic={v.hasSyntheticSorry} valueMVar={v.hasMVar} valueFVar={v.hasFVar}"
    Lean.logInfo s!"E6_IMAGE_POST_DECL present=true kind={kind} valuePresent={value.isSome} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} {valueFlags} closureCertified=false"
    for line in e6ImageStoredTypeFirstFVar info.type do
      Lean.logInfo line

end Feit.E6OriginalPrimeImageDomainR67
