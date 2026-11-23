import Mathlib.Lean.Elab.Term
import Feit.OddDOriginalY1SelectedProjectorTransportR67
import Feit.OddDOriginalCliffordExponentR58
import Feit.OrdinarySelectorCoordinateTransportR6
import Feit.OddDOriginalY1CaseBSaturationR66
import Feit.OddDOriginalRegularEmbeddingCaseBR57
import Feit.OddDOriginalRationalCoordinatesR55
import Feit.EmbeddedPairAutomorphismsR3
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Original selected Case B projector consumer with retained R57 incidence.
This source is uncompiled and awaits independent full public context/strict-own
review. Private construction now includes refined and literal pairs, exact
projector identity, selected scalar/multiplicity witness and actual R57 call.
The public theorem constructs those values and preserves the GIVEN character.
Precise actual centralizer/Clifford dictionary source binding remains explicit;
no statement credit or native acceptance is asserted by this source file. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalY1SelectedCaseBProjectorR67

section ClosureDiagnostic
open Lean Meta Elab Tactic

-- All bookkeeping uses imported value-backed types; no new inductive or structure.
-- Counts: pops, missing, printedEvents, lines, localCut, nodeCut, depthCut,
-- eventCut, textCut, pathCut, nameCut, nearCut, mvarRoots, levelRoots,
-- unavailableRoots, scannedRoots, knownOwnerFVars, pruned; then
-- lookedUpMVars, expandedAssignments, repeatedEdges, mvarCut, delayedOnly,
-- unassigned, missingDecl, missingGoal, assignedLevelValues.
private def caseBClosureClip (n : Nat) (s : String) : String :=
  String.ofList (s.toList.take n)

private def caseBClosureBump (r : IO.Ref (Array Nat)) (i : Nat) : IO Unit :=
  r.modify fun c => c.set! i (c[i]! + 1)

private def caseBClosureFlag (r : IO.Ref (Array Nat)) (i : Nat) : IO Unit :=
  r.modify fun c => c.set! i 1

private def caseBClosureName (r : IO.Ref (Array Nat)) (n : Name) : IO String := do
  let s := n.toString
  if s.length > 128 then caseBClosureFlag r 10
  return caseBClosureClip 128 s

private def caseBClosureLine (r : IO.Ref (Array Nat)) (s : String) : IO Unit := do
  let c ← r.get
  if c[3]! >= 16 then
    caseBClosureFlag r 8
  else
    if s.length > 1536 then caseBClosureFlag r 8
    IO.eprintln (caseBClosureClip 1536 s)
    (← IO.getStderr).flush
    caseBClosureBump r 3

private def caseBClosureRoot (r : IO.Ref (Array Nat)) (lctx : LocalContext)
    (mctx : MetavarContext) (rootId : MVarId) (label owner : String) (root : Expr)
    (fuel : Nat) : IO Unit := do
  caseBClosureBump r 15
  if root.hasExprMVar then caseBClosureBump r 12
  if root.hasLevelMVar then caseBClosureBump r 13
  let mut used := 0
  let mut pruned := 0
  let mut missingOwner := 0
  let mut depthCut := false
  let mut recent : List String := []
  let mut visited : List MVarId := [rootId] -- reserved root ID; only actual lookups are counted
  let emit : String → IO Unit := fun message => do
    let c ← r.get
    if c[2]! < 8 then
      caseBClosureLine r message
      caseBClosureBump r 2
    else
      caseBClosureFlag r 7
  -- Each assignment frame carries its permitted local context; no context scan.
  let mut stack : List (Expr × Nat × String × List String × LocalContext × String) :=
    [(root, 0, label, [], lctx, "CAPTURED_GOAL")]
  while !stack.isEmpty && used < fuel do
    let c ← r.get
    if c[0]! >= 32768 then break
    let (e, depth, path, near, ownerCtx, scope) :: rest := stack | break
    stack := rest
    used := used + 1
    caseBClosureBump r 0
    if !e.hasFVar && !e.hasExprMVar then
      pruned := pruned + 1
      caseBClosureBump r 17
    else if depth > 256 then
      depthCut := true
      caseBClosureFlag r 6
    else
      let child := fun (e' : Expr) (part : String) (ns : List String) =>
        (e', depth + 1, caseBClosureClip 256 (path ++ part), ns, ownerCtx, scope)
      if path.length + 12 > 256 then caseBClosureFlag r 9
      match e with
      | .fvar id =>
        let goalDecl := lctx.find? id
        let ownerDecl := ownerCtx.find? id
        if goalDecl.isNone then caseBClosureBump r 25
        match ownerDecl with
        | some d =>
          caseBClosureBump r 16
          let n ← caseBClosureName r d.userName
          if recent.length >= 8 then caseBClosureFlag r 11
          recent := (s!"{scope}:{n}#{d.index}" :: recent).take 8
        | none =>
          missingOwner := missingOwner + 1
          caseBClosureBump r 1
        if goalDecl.isNone || ownerDecl.isNone then
          let raw ← caseBClosureName r id.name
          emit s!"CASE_B_CLOSURE_FVAR root={label} owner={scope} raw={raw} presentGoal={goalDecl.isSome} presentOwner={ownerDecl.isSome} depth={depth} path={path} binders={String.intercalate "/" near} recentKnown={String.intercalate "/" recent}"
      | .mvar id =>
        if visited.contains id then
          -- A repeated edge is not a claim that this graph contains a cycle.
          caseBClosureBump r 20
        else if visited.length >= 32 then
          let c ← r.get
          if c[21]! == 0 then
            emit s!"CASE_B_CLOSURE_BOUNDARY kind=mvarIdCap limit=32 owner={scope} depth={depth} path={path}"
          caseBClosureFlag r 21
        else
          visited := id :: visited
          caseBClosureBump r 18
          let raw ← caseBClosureName r id.name
          match mctx.findDecl? id with
          | none =>
            caseBClosureBump r 24
            emit s!"CASE_B_CLOSURE_BOUNDARY kind=missingDecl raw={raw} owner={scope} depth={depth} path={path}"
          | some md =>
            match mctx.getExprAssignmentCore? id with
            | some value =>
              caseBClosureBump r 19
              if value.hasLevelMVar then caseBClosureBump r 26
              stack := (value, depth + 1, caseBClosureClip 256 (path ++ ".assignment"),
                near, md.lctx, raw) :: stack
            | none =>
              if (mctx.getDelayedMVarAssignmentCore? id).isSome then
                caseBClosureBump r 22
                emit s!"CASE_B_CLOSURE_BOUNDARY kind=delayedOnly raw={raw} owner={scope} depth={depth} path={path}"
              else
                caseBClosureBump r 23
                emit s!"CASE_B_CLOSURE_BOUNDARY kind=unassigned raw={raw} owner={scope} depth={depth} path={path}"
      | .app f a =>
        stack := child f ".fn" near :: child a ".arg" near :: stack
      | .lam n t b _ | .forallE n t b _ =>
        let name ← caseBClosureName r n
        if near.length >= 12 then caseBClosureFlag r 11
        let ns := (name :: near).take 12
        stack := child t ".domain" near :: child b ".body" ns :: stack
      | .letE n t v b _ =>
        let name ← caseBClosureName r n
        if near.length >= 12 then caseBClosureFlag r 11
        let ns := (name :: near).take 12
        stack := child t ".letType" near :: child v ".letValue" near ::
          child b ".letBody" ns :: stack
      | .mdata _ b => stack := child b ".mdata" near :: stack
      | .proj _ _ b => stack := child b ".proj" near :: stack
      | .bvar _ | .sort _ | .const _ _ | .lit _ => pure ()
  let nodeCut := !stack.isEmpty
  if nodeCut then caseBClosureFlag r 5
  let c ← r.get
  let ordinaryGraphWalkComplete := !nodeCut && !depthCut && c[21]! == 0 &&
    c[22]! == 0 && c[23]! == 0 && c[24]! == 0
  caseBClosureLine r s!"CASE_B_CLOSURE_ROOT root={label} owner={owner} fuel={fuel} used={used} pruned={pruned} pending={stack.length} missingOwner={missingOwner} hasFVar={root.hasFVar} hasExprMVar={root.hasExprMVar} hasLevelMVar={root.hasLevelMVar} ordinaryGraphWalkComplete={ordinaryGraphWalkComplete} nodeCut={nodeCut} depthCut={depthCut} closureCertified=false"

private def caseBClosureCapture (lctx : LocalContext) (mctx : MetavarContext)
    (savedGoal : MVarId) (savedType : Expr) : IO Unit := do
  let r ← IO.mkRef (Array.replicate 27 (0 : Nat))
  let mut locals := 0
  let mut mapped := 0
  let mut row : List String := []
  for d in lctx do
    if locals >= 256 then
      caseBClosureFlag r 4
      break
    locals := locals + 1
    if mapped < 64 then
      let raw ← caseBClosureName r d.fvarId.name
      let user ← caseBClosureName r d.userName
      if raw.length > 20 || user.length > 20 then caseBClosureFlag r 10
      row := row ++ [caseBClosureClip 20 raw ++ "=" ++ caseBClosureClip 20 user]
      mapped := mapped + 1
      if row.length == 22 then
        caseBClosureLine r s!"CASE_B_CLOSURE_LOCAL_MAP entries={String.intercalate ";" row}"
        row := []
  if !row.isEmpty then
    caseBClosureLine r s!"CASE_B_CLOSURE_LOCAL_MAP entries={String.intercalate ";" row}"
  let owner ← caseBClosureName r savedGoal.name
  let c ← r.get
  let mapCut := locals > mapped || c[4]! != 0
  caseBClosureLine r s!"CASE_B_CLOSURE_CONTEXT phase=after_checked_exact savedGoal={owner} inspected={locals} mapped={mapped} mapCut={mapCut} localCut={c[4]!} ownerContext=saved_main_goal"
  -- Reserve the saved goal ID within the same 32-ID budget. Reading the
  -- saved initial type is neither an MCtx lookup nor an assignment expansion.
  caseBClosureRoot r lctx mctx savedGoal "mainGoal.initialType" owner savedType 4096
  let c ← r.get
  caseBClosureLine r s!"CASE_B_CLOSURE_SUMMARY pops={c[0]!} missingOwner={c[1]!} printedEvents={c[2]!} linesBeforeSummary={c[3]!} localCut={c[4]!} nodeCut={c[5]!} depthCut={c[6]!} eventCut={c[7]!} textCut={c[8]!} pathCut={c[9]!} nameCut={c[10]!} nearCut={c[11]!} mvarRoots={c[12]!} levelRoots={c[13]!} unavailableRoots={c[14]!} scannedRoots={c[15]!} knownOwnerFVars={c[16]!} pruned={c[17]!} lookedUpMVars={c[18]!} expandedAssignments={c[19]!} repeatedEdges={c[20]!} mvarCut={c[21]!} delayedOnly={c[22]!} unassigned={c[23]!} missingDecl={c[24]!} missingGoal={c[25]!} assignedLevelValues={c[26]!} finalDeclarationClosureCertified=false"

elab "case_b_closure_exact " t:term : tactic => do
  let savedGoal ← getMainGoal
  let savedOwner ← savedGoal.getDecl
  liftM (m := IO) do
    IO.eprintln "CASE_B_CLOSURE_PHASE before_checked_exact=true closureCertified=false"
    (← IO.getStderr).flush
  closeMainGoalUsing `exact fun target _ => do
    let value ← elabTermEnsuringType t target
    liftM (m := IO) do
      IO.eprintln "CASE_B_CLOSURE_PHASE term_returned_before_checked_assignment=true closureCertified=false"
      (← IO.getStderr).flush
    return value
  -- Reached only if the normal checked close returned; no catch or second check.
  let mctx ← getMCtx
  liftM (m := IO) (caseBClosureCapture savedOwner.lctx mctx savedGoal savedOwner.type)

end ClosureDiagnostic

open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55

section Refined
variable {G C : Type} [Group G] [Group C] (phi : C →* G)

private abbrev RefinedPair := G ⧸ phi.range
private def refinedBase : RefinedPair phi := QuotientGroup.mk 1

private theorem refined_base_orbit (p : RefinedPair phi) :
    ∃ g : G, g • refinedBase phi = p := by
  refine ⟨p.out, ?_⟩
  simpa only [refinedBase, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    using (QuotientGroup.out_eq' p)

private theorem refined_base_fixed (c : C) :
    phi c • refinedBase phi = refinedBase phi := by
  change QuotientGroup.mk (phi c * 1) = QuotientGroup.mk (1 : G)
  rw [mul_one]
  apply QuotientGroup.eq.mpr
  simpa only [mul_one] using phi.range.inv_mem (show phi c ∈ phi.range from ⟨c, rfl⟩)

private theorem refined_base_lift (g : G)
    (hg : g • refinedBase phi = refinedBase phi) : ∃ c : C, phi c = g := by
  have hq : (QuotientGroup.mk (1 : G) : RefinedPair phi) = QuotientGroup.mk g := by
    simpa only [refinedBase, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] using hg.symm
  have hmem : g ∈ phi.range := by
    simpa only [inv_one, one_mul] using (QuotientGroup.eq.mp hq)
  exact hmem
end Refined

/- The literal pair orbit is represented by cosets of its existing exact
subgroup-character stabilizer. This is separate from RefinedPair. The
stabilizer uses the actual character, not a new pair-preservation predicate. -/
section LiteralOrbit
variable {G C : Type} [Group G] [Group C]
  (N : Subgroup G) [N.Normal] (U0 : Subgroup N) (theta0 : Irr U0)
  (phi : C →* G) (act : C →* MulAut U0)
  (hlabel : ∀ c u, theta0 (act c u) = theta0 u)
  (hconj : ∀ c (u : U0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U0) : N) : G))

private def literalPairStabilizer : Subgroup G :=
  (EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0).comap
    (MulAut.conjNormal : G →* MulAut N)

private abbrev LiteralPair := G ⧸ literalPairStabilizer N U0 theta0

include hlabel hconj in
private theorem centralizer_le_literalPair : phi.range ≤ literalPairStabilizer N U0 theta0 := by
  rintro _ ⟨c, rfl⟩
  change MulAut.conjNormal (phi c) ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0
  apply EmbeddedPairAutomorphismsR3.mem_of_equiv U0 theta0
    (MulEquiv.refl U0) theta0 (fun _ => rfl) (MulAut.conjNormal (phi c)) (act c)
  · intro u
    apply Subtype.ext
    change (((act c u : U0) : N) : G) = phi c * ((u : N) : G) * (phi c)⁻¹
    exact (hconj c u).symm
  · exact hlabel c

private def toLiteral (p : RefinedPair phi) : LiteralPair N U0 theta0 :=
  Quotient.liftOn' p (fun g : G => QuotientGroup.mk g) (by
    intro g h hgh
    apply QuotientGroup.eq.mpr
    exact centralizer_le_literalPair N U0 theta0 phi act hlabel hconj
      (QuotientGroup.leftRel_apply.mp hgh))

private theorem toLiteral_mk (g : G) :
    toLiteral N U0 theta0 phi act hlabel hconj (QuotientGroup.mk g) =
      QuotientGroup.mk g := rfl

private theorem toLiteral_surjective :
    Function.Surjective (toLiteral N U0 theta0 phi act hlabel hconj) := by
  intro p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  exact ⟨QuotientGroup.mk g, rfl⟩

private theorem toLiteral_equivariant (g : G) (p : RefinedPair phi) :
    toLiteral N U0 theta0 phi act hlabel hconj (g • p) =
      g • toLiteral N U0 theta0 phi act hlabel hconj p := by
  refine Quotient.inductionOn' p ?_
  intro h
  rfl

/- The only descent step needed after the retained R57 result. In the final
caller `positive` is the actual literal full-projector nonzero predicate and
hrefined is DERIVED by R57 after identifying its U/theta fields. Neither is
accepted as a new public manuscript-conclusion assumption. -/
private theorem contributing_orbit_descends (positive : LiteralPair N U0 theta0 → Prop)
    (hrefined : ∃ p : RefinedPair phi,
      positive (toLiteral N U0 theta0 phi act hlabel hconj p) ∧
      ∀ q : RefinedPair phi,
        positive (toLiteral N U0 theta0 phi act hlabel hconj q) ↔
          ∃ n : N, (n : G) • p = q) :
    ∃ p : LiteralPair N U0 theta0, positive p ∧
      ∀ q : LiteralPair N U0 theta0,
        positive q ↔ ∃ n : N, (n : G) • p = q := by
  obtain ⟨p, hp, hsame⟩ := hrefined
  refine ⟨toLiteral N U0 theta0 phi act hlabel hconj p, hp, ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨r, hr⟩ := toLiteral_surjective N U0 theta0 phi act hlabel hconj q
    obtain ⟨n, hn⟩ := (hsame r).mp (hr.symm ▸ hq)
    refine ⟨n, ?_⟩
    rw [← toLiteral_equivariant, hn, hr]
  · rintro ⟨n, rfl⟩
    rw [← toLiteral_equivariant]
    exact (hsame ((n : G) • p)).mpr ⟨n, rfl⟩
end LiteralOrbit

/- Concrete original refined U/theta families. Their only input pair will be
   the SAME supportedClass's Uin/thetaN in the public consumer. The transition
   element is derived from coset equality, never supplied as an outcome. -/
section RefinedFamilies
variable {G C : Type} [Group G] [Group C]
  (N : Subgroup G) [N.Normal] (U0 : Subgroup N) (theta0 : Irr U0)
  (phi : C →* G) (act : C →* MulAut U0)
  (hlabel : ∀ c u, theta0 (act c u) = theta0 u)
  (hconj : ∀ c (u : U0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U0) : N) : G))

private def refinedRepresentative (p : RefinedPair phi) : G :=
  if p = refinedBase phi then 1 else p.out

private theorem refined_representative_base :
    refinedRepresentative phi (refinedBase phi) = 1 := by
  simp [refinedRepresentative]

private theorem refined_representative_class (p : RefinedPair phi) :
    (QuotientGroup.mk (refinedRepresentative phi p) : RefinedPair phi) = p := by
  unfold refinedRepresentative
  split_ifs with hp
  · exact hp.symm
  · exact QuotientGroup.out_eq' p

private theorem refined_transition_exists (g : G) (p : RefinedPair phi) :
    ∃ c : C, refinedRepresentative phi (g • p) =
      g * refinedRepresentative phi p * phi c := by
  have he : (QuotientGroup.mk (g * refinedRepresentative phi p) : RefinedPair phi) =
      QuotientGroup.mk (refinedRepresentative phi (g • p)) := by
    calc
      _ = g • (QuotientGroup.mk (refinedRepresentative phi p) : RefinedPair phi) := rfl
      _ = g • p := congrArg (fun q : RefinedPair phi => g • q)
        (refined_representative_class phi p)
      _ = _ := (refined_representative_class phi (g • p)).symm
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp he
  refine ⟨c, ?_⟩
  rw [hc]
  group

private def refinedTransition (g : G) (p : RefinedPair phi) : C :=
  Classical.choose (refined_transition_exists phi g p)

private theorem refined_transition_eq (g : G) (p : RefinedPair phi) :
    refinedRepresentative phi (g • p) =
      g * refinedRepresentative phi p * phi (refinedTransition phi g p) :=
  Classical.choose_spec (refined_transition_exists phi g p)

private def refinedUpper (p : RefinedPair phi) : Subgroup N :=
  U0.map (MulAut.conjNormal (refinedRepresentative phi p)).toMonoidHom

private def refinedUpperCoordinates (p : RefinedPair phi) : U0 ≃* refinedUpper N U0 phi p :=
  (MulAut.conjNormal (refinedRepresentative phi p)).subgroupMap U0

private def refinedTheta (p : RefinedPair phi) : Irr (refinedUpper N U0 phi p) :=
  VirtualFiberProduct.pullbackIrr (refinedUpperCoordinates N U0 phi p).symm theta0

private theorem refined_theta_coordinates (p : RefinedPair phi) (u : U0) :
    refinedTheta N U0 theta0 phi p (refinedUpperCoordinates N U0 phi p u) = theta0 u := by
  simp only [refinedTheta, VirtualFiberProduct.pullbackIrr_apply,
    MulEquiv.symm_apply_apply]

private theorem refined_upper_base : refinedUpper N U0 phi (refinedBase phi) = U0 := by
  change U0.map (MulAut.conjNormal (refinedRepresentative phi (refinedBase phi))).toMonoidHom = U0
  rw [refined_representative_base]
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have hyx : y = x := by simpa using he
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, by simp⟩

private def refinedUpperMove (g : G) (p : RefinedPair phi) :
    refinedUpper N U0 phi p ≃* refinedUpper N U0 phi (g • p) :=
  (refinedUpperCoordinates N U0 phi p).symm.trans
    ((act (refinedTransition phi g p)).symm.trans
      (refinedUpperCoordinates N U0 phi (g • p)))

include hconj in
private theorem refined_upper_move_value (g : G) (p : RefinedPair phi)
    (u : refinedUpper N U0 phi p) :
    (refinedUpperMove N U0 phi act g p u : N) = (MulAut.conjNormal g) (u : N) := by
  let c := refinedTransition phi g p
  let u0 := (refinedUpperCoordinates N U0 phi p).symm u
  let v := (act c).symm u0
  have hu : refinedRepresentative phi p * ((u0 : N) : G) *
      (refinedRepresentative phi p)⁻¹ = ((u : N) : G) :=
    congrArg (fun t : refinedUpper N U0 phi p => ((t : N) : G))
      ((refinedUpperCoordinates N U0 phi p).apply_symm_apply u)
  have hc : phi c * ((v : N) : G) * (phi c)⁻¹ = ((u0 : N) : G) := by
    simpa only [v, MulEquiv.apply_symm_apply] using hconj c v
  apply Subtype.ext
  change refinedRepresentative phi (g • p) * ((v : N) : G) *
      (refinedRepresentative phi (g • p))⁻¹ = g * ((u : N) : G) * g⁻¹
  rw [refined_transition_eq]
  change (g * refinedRepresentative phi p * phi c) * ((v : N) : G) *
      (g * refinedRepresentative phi p * phi c)⁻¹ = g * ((u : N) : G) * g⁻¹
  calc
    _ = g * (refinedRepresentative phi p *
          (phi c * ((v : N) : G) * (phi c)⁻¹) *
          (refinedRepresentative phi p)⁻¹) * g⁻¹ := by group
    _ = g * (refinedRepresentative phi p * ((u0 : N) : G) *
          (refinedRepresentative phi p)⁻¹) * g⁻¹ := by rw [hc]
    _ = g * ((u : N) : G) * g⁻¹ := by rw [hu]

include hlabel in
private theorem refined_theta_move (g : G) (p : RefinedPair phi)
    (u : refinedUpper N U0 phi p) :
    refinedTheta N U0 theta0 phi (g • p) (refinedUpperMove N U0 phi act g p u) =
      refinedTheta N U0 theta0 phi p u := by
  simp only [refinedTheta, VirtualFiberProduct.pullbackIrr_apply]
  change theta0 ((refinedUpperCoordinates N U0 phi (g • p)).symm
      (refinedUpperCoordinates N U0 phi (g • p)
        ((act (refinedTransition phi g p)).symm
          ((refinedUpperCoordinates N U0 phi p).symm u)))) =
    theta0 ((refinedUpperCoordinates N U0 phi p).symm u)
  rw [MulEquiv.symm_apply_apply]
  simpa only [MulEquiv.apply_symm_apply] using
    (hlabel (refinedTransition phi g p)
      ((act (refinedTransition phi g p)).symm
        ((refinedUpperCoordinates N U0 phi p).symm u))).symm
/- The finite acting subgroup is the literal image of B0 inside N,
   transported through those SAME representatives. Normality is used only
   for the actual C-action on B0; no abstract B-family is supplied. -/
variable (hphi : Function.Injective phi) (B0 : Subgroup C) [B0.Normal]
  (hBN : B0.map phi ≤ N)

private def originalFiniteImage : Subgroup N := (B0.map phi).subgroupOf N

private def originalFiniteCoordinates : B0 ≃* originalFiniteImage N phi B0 :=
  (B0.equivMapOfInjective phi hphi).trans (Subgroup.subgroupOfEquivOfLe hBN).symm

private theorem original_finite_coordinates_value (b : B0) :
    (((originalFiniteCoordinates N phi hphi B0 hBN b) : N) : G) = phi b := rfl

private def originalFiniteAction : C →* MulAut (originalFiniteImage N phi B0) :=
  (MulAut.congr (originalFiniteCoordinates N phi hphi B0 hBN)).toMonoidHom.comp
    (MulAut.conjNormal : C →* MulAut B0)

private theorem original_finite_action_conjugation (c : C)
    (b : originalFiniteImage N phi B0) :
    phi c * ((b : N) : G) * (phi c)⁻¹ =
      (((originalFiniteAction N phi hphi B0 hBN c b :
        originalFiniteImage N phi B0) : N) : G) := by
  let b0 := (originalFiniteCoordinates N phi hphi B0 hBN).symm b
  have hb : phi b0 = ((b : N) : G) :=
    congrArg (fun t : originalFiniteImage N phi B0 => ((t : N) : G))
      ((originalFiniteCoordinates N phi hphi B0 hBN).apply_symm_apply b)
  change phi c * ((b : N) : G) * (phi c)⁻¹ = phi (c * (b0 : C) * c⁻¹)
  rw [map_mul, map_mul, map_inv, hb]

private def refinedFinite (p : RefinedPair phi) : Subgroup N :=
  refinedUpper N (originalFiniteImage N phi B0) phi p

private def refinedFiniteMove (g : G) (p : RefinedPair phi) :
    refinedFinite N phi B0 p ≃* refinedFinite N phi B0 (g • p) :=
  refinedUpperMove N (originalFiniteImage N phi B0) phi
    (originalFiniteAction N phi hphi B0 hBN) g p

private theorem refined_finite_move_value (g : G) (p : RefinedPair phi)
    (b : refinedFinite N phi B0 p) :
    (refinedFiniteMove N phi hphi B0 hBN g p b : N) =
      (MulAut.conjNormal g) (b : N) :=
  refined_upper_move_value N (originalFiniteImage N phi B0) phi
    (originalFiniteAction N phi hphi B0 hBN)
    (original_finite_action_conjugation N phi hphi B0 hBN) g p b

include hBN in
private theorem refined_finite_base_image :
    (refinedFinite N phi B0 (refinedBase phi)).map N.subtype = B0.map phi := by
  change (refinedUpper N (originalFiniteImage N phi B0) phi (refinedBase phi)).map
    N.subtype = B0.map phi
  rw [refined_upper_base]
  exact Subgroup.map_subgroupOf_eq_of_le hBN

/- Construct j from literal membership in the existing full theta stabilizer,
   rather than accepting a representation action or an equivariance outcome. -/
include hlabel hconj in
private theorem original_finite_le_lower :
    originalFiniteImage N phi B0 ≤ SelectorStabilizerGeometryR2.originalLower U0 theta0 := by
  intro b hb
  change (b : G) ∈ B0.map phi at hb
  obtain ⟨c, _hc, he⟩ := hb
  have heAut : (MulAut.conjNormal (phi c) : MulAut N) = MulAut.conj b := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change phi c * (x : G) * (phi c)⁻¹ = (b : G) * (x : G) * (b : G)⁻¹
    rw [he]
  have hp := centralizer_le_literalPair N U0 theta0 phi act hlabel hconj
    (show phi c ∈ phi.range from ⟨c, rfl⟩)
  change MulAut.conjNormal (phi c) ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0 at hp
  rw [heAut] at hp
  obtain ⟨hpres, htheta⟩ :=
    (EmbeddedPairAutomorphismsR3.mem_pairStabilizer_iff U0 theta0 (MulAut.conj b)).mp hp
  have hn : b ∈ Subgroup.normalizer (U0 : Set N) :=
    Subgroup.mem_normalizer_iff.mpr (fun x => (hpres x).symm)
  apply (OrdinarySelectorCoordinateTransportR6.mem_originalLower_iff U0 theta0 b).mpr
  refine ⟨hn, ?_⟩
  have hact : U0.normalizerMonoidHom ⟨b, hn⟩ =
      BKNT.restrictedAutomorphism U0 ⟨MulAut.conj b, hpres⟩ := by
    ext u
    rfl
  intro u
  rw [hact]
  exact htheta u

private theorem refined_theta_as_coordinate (p : RefinedPair phi) :
    refinedTheta N U0 theta0 phi p =
      OrdinarySelectorCoordinateTransportR6.eta
        (MulAut.conjNormal (refinedRepresentative phi p)) U0 theta0 := by
  have he : OrdinarySelectorCoordinateTransportR6.upperEquiv
      (MulAut.conjNormal (refinedRepresentative phi p)) U0 =
      refinedUpperCoordinates N U0 phi p := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    rfl
  unfold refinedTheta OrdinarySelectorCoordinateTransportR6.eta
  rw [he] <;> rfl

include hlabel hconj in
private theorem refined_finite_le_lower (p : RefinedPair phi) :
    refinedFinite N phi B0 p ≤ SelectorStabilizerGeometryR2.originalLower
      (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p) := by
  intro b hb
  let bp : refinedUpper N (originalFiniteImage N phi B0) phi p := ⟨b, hb⟩
  let b0 := (refinedUpperCoordinates N (originalFiniteImage N phi B0) phi p).symm bp
  have hv : MulAut.conjNormal (refinedRepresentative phi p) (b0 : N) = b :=
    congrArg Subtype.val
      ((refinedUpperCoordinates N (originalFiniteImage N phi B0) phi p).apply_symm_apply bp)
  have hbase := original_finite_le_lower N U0 theta0 phi act hlabel hconj B0 b0.property
  have ht := (OrdinarySelectorCoordinateTransportR6.lower_mem_iff
    (MulAut.conjNormal (refinedRepresentative phi p)) U0 theta0 (b0 : N)).mpr hbase
  rw [← refined_theta_as_coordinate N U0 theta0 phi p] at ht
  exact hv ▸ ht

private def refinedJ (p : RefinedPair phi) : refinedFinite N phi B0 p →*
    stabilizer (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p) :=
  (SourceSelectorCoverR2.stabilizerEquivOriginal
    (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p)).symm.toMonoidHom.comp
      (Subgroup.inclusion (refined_finite_le_lower N U0 theta0 phi act hlabel hconj B0 p))

private theorem refined_j_value (p : RefinedPair phi) (b : refinedFinite N phi B0 p) :
    inclusion (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p)
      (refinedJ N U0 theta0 phi act hlabel hconj B0 p b) = (b : N) :=
  congrArg Subtype.val ((SourceSelectorCoverR2.stabilizerEquivOriginal
    (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p)).apply_symm_apply
      (Subgroup.inclusion (refined_finite_le_lower N U0 theta0 phi act hlabel hconj B0 p) b))

private theorem refined_j_move (g : G) (p : RefinedPair phi)
    (b : refinedFinite N phi B0 p) :
    inclusion (refinedUpper N U0 phi (g • p)) (refinedTheta N U0 theta0 phi (g • p))
      (refinedJ N U0 theta0 phi act hlabel hconj B0 (g • p)
        (refinedFiniteMove N phi hphi B0 hBN g p b)) =
      MulAut.conjNormal g (inclusion (refinedUpper N U0 phi p)
        (refinedTheta N U0 theta0 phi p) (refinedJ N U0 theta0 phi act hlabel hconj B0 p b)) := by
  rw [refined_j_value, refined_j_value]
  exact refined_finite_move_value N phi hphi B0 hBN g p b

end RefinedFamilies

/- The literal pair is a dependent subgroup-character pair, not just a
   trace or dimension. Equality of these pairs identifies the entire original
   isotypic representation, including its full normalizer-in-N stabilizer. -/
private theorem projector_positive_pair_eq {A : Type} [Group A] [Finite A]
    (chi : Irr A) (x y : (L : Subgroup A) × Irr L) (hxy : x = y) :
    (0 < Module.finrank ℂ (space chi.realization.representation x.1 x.2)) ↔
      (0 < Module.finrank ℂ (space chi.realization.representation y.1 y.2)) :=
  hxy ▸ Iff.rfl

section LiteralProjectors
variable {G C : Type} [Group G] [Group C]
  (N : Subgroup G) [N.Normal] (U0 : Subgroup N) (theta0 : Irr U0)
  (phi : C →* G) (act : C →* MulAut U0)
  (hlabel : ∀ c u, theta0 (act c u) = theta0 u)
  (hconj : ∀ c (u : U0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U0) : N) : G))

private theorem pair_eq_of_ambient_equiv {H K : Subgroup N}
    (thetaH : Irr H) (thetaK : Irr K) (e : H ≃* K)
    (he : ∀ u : H, (e u : N) = (u : N))
    (htheta : ∀ u : H, thetaK (e u) = thetaH u) :
    (⟨H, thetaH⟩ : (L : Subgroup N) × Irr L) = ⟨K, thetaK⟩ := by
  have hHK : H = K := by
    apply le_antisymm
    · intro x hx
      have ht := (e ⟨x, hx⟩).property
      simpa only [he] using ht
    · intro x hx
      obtain ⟨u, hu⟩ := e.surjective ⟨x, hx⟩
      have hux : (u : N) = x := (he u).symm.trans (congrArg Subtype.val hu)
      exact hux ▸ u.property
  subst K
  have hthetaEq : thetaH = thetaK := by
    apply Irr.ext
    intro u
    have ht := htheta u
    rw [show e u = u from Subtype.ext (he u)] at ht
    exact ht.symm
  subst thetaK
  rfl

private def originalPairAt (g : G) : (L : Subgroup N) × Irr L :=
  ⟨U0.map (MulAut.conjNormal g).toMonoidHom,
    VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U0).symm theta0⟩

private theorem original_pair_at_same_coset (g h : G)
    (hgh : g⁻¹ * h ∈ literalPairStabilizer N U0 theta0) :
    originalPairAt N U0 theta0 g = originalPairAt N U0 theta0 h := by
  let k := g⁻¹ * h
  let a := (MulAut.conjNormal g).subgroupMap U0
  let b := (MulAut.conjNormal h).subgroupMap U0
  change MulAut.conjNormal (g⁻¹ * h) ∈
    EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0 at hgh
  obtain ⟨hpres, hfixed⟩ :=
    (EmbeddedPairAutomorphismsR3.mem_pairStabilizer_iff U0 theta0
      (MulAut.conjNormal k)).mp hgh
  let beta : MulAut U0 := BKNT.restrictedAutomorphism U0 ⟨MulAut.conjNormal k, hpres⟩
  let e : (originalPairAt N U0 theta0 g).1 ≃* (originalPairAt N U0 theta0 h).1 :=
    a.symm.trans (beta.symm.trans b)
  have he : ∀ u, (e u : N) = (u : N) := by
    intro u
    let u0 := a.symm u
    let v := beta.symm u0
    have hu : g * ((u0 : N) : G) * g⁻¹ = ((u : N) : G) :=
      congrArg (fun t : U0.map (MulAut.conjNormal g).toMonoidHom => ((t : N) : G))
        (a.apply_symm_apply u)
    have hk : k * ((v : N) : G) * k⁻¹ = ((u0 : N) : G) :=
      congrArg (fun t : U0 => ((t : N) : G)) (beta.apply_symm_apply u0)
    have hh : h = g * k := by dsimp [k]; group
    apply Subtype.ext
    change h * ((v : N) : G) * h⁻¹ = ((u : N) : G)
    rw [hh]
    calc
      _ = g * (k * ((v : N) : G) * k⁻¹) * g⁻¹ := by group
      _ = g * ((u0 : N) : G) * g⁻¹ := by rw [hk]
      _ = ((u : N) : G) := hu
  have ht : ∀ u, (originalPairAt N U0 theta0 h).2 (e u) =
      (originalPairAt N U0 theta0 g).2 u := by
    intro u
    calc
      _ = theta0 (b.symm (e u)) := VirtualFiberProduct.pullbackIrr_apply b.symm theta0 (e u)
      _ = theta0 (beta.symm (a.symm u)) :=
        congrArg theta0 (b.symm_apply_apply (beta.symm (a.symm u)))
      _ = theta0 (a.symm u) := by
        have hb : theta0 (beta (beta.symm (a.symm u))) =
            theta0 (beta.symm (a.symm u)) := hfixed (beta.symm (a.symm u))
        simpa only [MulEquiv.apply_symm_apply] using hb.symm
      _ = _ := (VirtualFiberProduct.pullbackIrr_apply a.symm theta0 u).symm
  exact pair_eq_of_ambient_equiv N
    (originalPairAt N U0 theta0 g).2 (originalPairAt N U0 theta0 h).2 e he ht

private def literalPairData (p : LiteralPair N U0 theta0) : (L : Subgroup N) × Irr L :=
  Quotient.liftOn' p (originalPairAt N U0 theta0) (by
    intro g h hgh
    exact original_pair_at_same_coset N U0 theta0 g h
      (QuotientGroup.leftRel_apply.mp hgh))

private def literalUpper (p : LiteralPair N U0 theta0) : Subgroup N :=
  (literalPairData N U0 theta0 p).1

private def literalTheta (p : LiteralPair N U0 theta0) : Irr (literalUpper N U0 theta0 p) :=
  (literalPairData N U0 theta0 p).2

private theorem refined_pair_eq_literal (p : RefinedPair phi) :
    (⟨refinedUpper N U0 phi p, refinedTheta N U0 theta0 phi p⟩ : (L : Subgroup N) × Irr L) =
      literalPairData N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj p) := by
  calc
    _ = originalPairAt N U0 theta0 (refinedRepresentative phi p) := rfl
    _ = literalPairData N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj
        (QuotientGroup.mk (refinedRepresentative phi p))) := rfl
    _ = _ := congrArg (fun q : RefinedPair phi =>
      literalPairData N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj q))
        (refined_representative_class phi p)

variable [Finite G]

private theorem refined_literal_positive_iff (chi : Irr N) (p : RefinedPair phi) :
    (0 < Module.finrank ℂ (space chi.realization.representation
      (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p))) ↔
    (0 < Module.finrank ℂ (space chi.realization.representation
      (literalUpper N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj p))
      (literalTheta N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj p)))) :=
  projector_positive_pair_eq chi
    ⟨refinedUpper N U0 phi p, refinedTheta N U0 theta0 phi p⟩
    (literalPairData N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj p))
    (refined_pair_eq_literal N U0 theta0 phi act hlabel hconj p)

private theorem refined_literal_irreducible_iff (chi : Irr N) (p : RefinedPair phi) :
    Representation.IsIrreducible (representation chi.realization.representation
      (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p)) ↔
    Representation.IsIrreducible (representation chi.realization.representation
      (literalUpper N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj p))
      (literalTheta N U0 theta0 (toLiteral N U0 theta0 phi act hlabel hconj p))) :=
  Eq.to_iff (congrArg (fun d : (L : Subgroup N) × Irr L =>
    Representation.IsIrreducible (representation chi.realization.representation d.1 d.2))
      (refined_pair_eq_literal N U0 theta0 phi act hlabel hconj p))
end LiteralProjectors

/- R57's restricted-character predicate is exactly positivity of the same
   finite-dimensional projector. No condition on j's image is needed. -/
private theorem restricted_character_nonzero_iff_positive
    {A B V : Type} [Monoid A] [Monoid B] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ A V) (j : B →* A) :
    (Representation.character (R.comp j)) ≠ 0 ↔ 0 < Module.finrank ℂ V := by
  constructor
  · intro hn
    by_contra hp
    have hz : Module.finrank ℂ V = 0 := Nat.eq_zero_of_not_pos hp
    letI : Subsingleton V := Module.finrank_zero_iff.mp hz
    apply hn
    funext g
    have hg : (R.comp j) g = 0 := Subsingleton.elim _ _
    simp only [Representation.character, hg, map_zero] <;> rfl
  · intro hp hz
    have h := congrFun hz 1
    change Representation.character (R.comp j) (1 : B) = (0 : ℂ) at h
    rw [Representation.char_one] at h
    have hd : Module.finrank ℂ V = 0 := by exact_mod_cast h
    omega

/- Internal consumer of the retained R57 conclusion on the constructed
   refined data. Its hrefined argument is a private proof parameter which
   MUST be filled by the actual R57 application in the public original caller;
   it is not an admissible public manuscript input. -/
section RefinedResult
variable {G C : Type} [Group G] [Finite G] [Group C]
  (N : Subgroup G) [N.Normal] (U0 : Subgroup N) (theta0 : Irr U0)
  (phi : C →* G) (act : C →* MulAut U0)
  (hlabel : ∀ c u, theta0 (act c u) = theta0 u)
  (hconj : ∀ c (u : U0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U0) : N) : G))
  (B0 : Subgroup C) [B0.Normal]

private theorem original_pair_one :
    originalPairAt N U0 theta0 (1 : G) = (⟨U0, theta0⟩ : (L : Subgroup N) × Irr L) := by
  let e : U0 ≃* (originalPairAt N U0 theta0 (1 : G)).1 :=
    (MulAut.conjNormal (1 : G)).subgroupMap U0
  apply Eq.symm
  apply pair_eq_of_ambient_equiv N theta0 (originalPairAt N U0 theta0 (1 : G)).2 e
  · intro u
    apply Subtype.ext
    change (1 : G) * ((u : N) : G) * (1 : G)⁻¹ = ((u : N) : G)
    simp only [inv_one, one_mul, mul_one]
  · intro u
    exact (VirtualFiberProduct.pullbackIrr_apply e.symm theta0 (e u)).trans
      (congrArg theta0 (e.symm_apply_apply u))

private theorem refined_base_pair :
    (⟨refinedUpper N U0 phi (refinedBase phi),
      refinedTheta N U0 theta0 phi (refinedBase phi)⟩ : (L : Subgroup N) × Irr L) =
      ⟨U0, theta0⟩ := by
  change originalPairAt N U0 theta0 (refinedRepresentative phi (refinedBase phi)) = _
  rw [refined_representative_base]
  exact original_pair_one N U0 theta0

include hlabel hconj in
private theorem original_refined_result_to_literal (chi : Irr N)
    (hrefined : ∃ p : RefinedPair phi,
      (Representation.character ((representation chi.realization.representation
        (refinedUpper N U0 phi p) (refinedTheta N U0 theta0 phi p)).comp
          (refinedJ N U0 theta0 phi act hlabel hconj B0 p))) ≠ 0 ∧
      (∀ q : RefinedPair phi,
        ((Representation.character ((representation chi.realization.representation
          (refinedUpper N U0 phi q) (refinedTheta N U0 theta0 phi q)).comp
            (refinedJ N U0 theta0 phi act hlabel hconj B0 q))) ≠ 0 ↔
          ∃ n : N, (n : G) • p = q)) ∧
      (∀ q : RefinedPair phi,
        (Representation.character ((representation chi.realization.representation
          (refinedUpper N U0 phi q) (refinedTheta N U0 theta0 phi q)).comp
            (refinedJ N U0 theta0 phi act hlabel hconj B0 q))) ≠ 0 →
          Representation.IsIrreducible (representation chi.realization.representation
            (refinedUpper N U0 phi q) (refinedTheta N U0 theta0 phi q)))) :
    ∃ p : LiteralPair N U0 theta0,
      0 < Module.finrank ℂ (space chi.realization.representation
        (literalUpper N U0 theta0 p) (literalTheta N U0 theta0 p)) ∧
      (∀ q : LiteralPair N U0 theta0,
        (0 < Module.finrank ℂ (space chi.realization.representation
          (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q)) ↔
            ∃ n : N, (n : G) • p = q)) ∧
      (∀ q : LiteralPair N U0 theta0,
        0 < Module.finrank ℂ (space chi.realization.representation
          (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q)) →
        Representation.IsIrreducible (representation chi.realization.representation
          (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q))) := by
  let positive (q : LiteralPair N U0 theta0) :=
    0 < Module.finrank ℂ (space chi.realization.representation
      (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q))
  have hiff (q : RefinedPair phi) :
      (Representation.character ((representation chi.realization.representation
        (refinedUpper N U0 phi q) (refinedTheta N U0 theta0 phi q)).comp
          (refinedJ N U0 theta0 phi act hlabel hconj B0 q))) ≠ 0 ↔
        positive (toLiteral N U0 theta0 phi act hlabel hconj q) :=
    (restricted_character_nonzero_iff_positive
      (representation chi.realization.representation
        (refinedUpper N U0 phi q) (refinedTheta N U0 theta0 phi q))
      (refinedJ N U0 theta0 phi act hlabel hconj B0 q)).trans
        (refined_literal_positive_iff N U0 theta0 phi act hlabel hconj chi q)
  obtain ⟨p, hp, horbit, hirr⟩ := hrefined
  have hdata : ∃ p : RefinedPair phi,
      positive (toLiteral N U0 theta0 phi act hlabel hconj p) ∧
      ∀ q : RefinedPair phi,
        positive (toLiteral N U0 theta0 phi act hlabel hconj q) ↔
          ∃ n : N, (n : G) • p = q :=
    ⟨p, (hiff p).mp hp, fun q => (hiff q).symm.trans (horbit q)⟩
  obtain ⟨p0, hp0, hall⟩ :=
    contributing_orbit_descends N U0 theta0 phi act hlabel hconj positive hdata
  refine ⟨p0, hp0, hall, ?_⟩
  intro q hq
  obtain ⟨r, hr⟩ := toLiteral_surjective N U0 theta0 phi act hlabel hconj q
  have hpos : positive (toLiteral N U0 theta0 phi act hlabel hconj r) := hr.symm ▸ hq
  have hi := (refined_literal_irreducible_iff N U0 theta0 phi act hlabel hconj chi r).mp
    (hirr r ((hiff r).mpr hpos))
  exact hr ▸ hi
end RefinedResult

/- Private implementation of the exact scalar-to-anchor inference. The public
original caller will obtain hocc from the R54 multiplicity-one conclusion and
hscalar from R58 original_scalar_action plus the SAME hnegative. -/
private theorem occurring_negative {B V : Type} [Group B] [Finite B]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ B V) (eta : Irr B) (z : Subgroup.center B)
    (hocc : characterInnerProduct (eta : B → ℂ) R.character ≠ 0)
    (hscalar : R z = (-1 : ℂ) • (1 : Module.End ℂ V)) :
    eta.realization.centralCharacter z ≠ 1 := by
  letI : Representation.IsIrreducible eta.realization.representation :=
    eta.realization.irreducible
  have hocc' : characterInnerProduct eta.realization.character R.character ≠ 0 := by
    simpa only [Irr.realization_character] using hocc
  obtain ⟨f, hf⟩ :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      eta.realization.representation R).mp hocc'
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hs : eta.realization.representation z =
      (-1 : ℂ) • (1 : Module.End ℂ (Fin eta.realization.dimension → ℂ)) := by
    apply LinearMap.ext
    intro v
    apply hinj
    rw [f.isIntertwining]
    change R z (f v) = f ((-1 : ℂ) • v)
    rw [hscalar]
    simp
  rw [eta.realization.representation_center z] at hs
  have hv := congrArg
    (fun T : Module.End ℂ (Fin eta.realization.dimension → ℂ) =>
      T (fun _ => 1) ⟨0, eta.realization.degree_pos⟩) hs
  have hvalue : (eta.realization.centralCharacter z : ℂ) = -1 := by
    simpa using hv
  intro heq
  have hone := congrArg (fun t : ℂˣ => (t : ℂ)) heq
  rw [hvalue] at hone
  norm_num at hone

private theorem transported_negative {B A : Type} [Group B] [Group A]
    (e : B ≃* A) (eta : Irr B) (z : Subgroup.center B)
    (hnegative : eta.realization.centralCharacter z ≠ 1) :
    (VirtualFiberProduct.pullbackIrr e.symm eta).realization.centralCharacter
      (centerMapOfSurjective e.toMonoidHom e.surjective z) ≠ 1 := by
  let pi : A →* B := e.symm.toMonoidHom
  have hpi : Function.Surjective pi := fun b => ⟨e b, e.symm_apply_apply b⟩
  let pulled := eta.realization.pullback pi hpi
  let lifted : Subgroup.center A := centerMapOfSurjective e.toMonoidHom e.surjective z
  have hc : (VirtualFiberProduct.pullbackIrr e.symm eta).realization.character =
      pulled.character := Irr.realization_character (VirtualFiberProduct.pullbackIrr e.symm eta)
  have hz : centerMapOfSurjective pi hpi lifted = z := by
    apply Subtype.ext
    exact e.symm_apply_apply z
  have hpull : pulled.centralCharacter lifted = eta.realization.centralCharacter z :=
    (congrArg (fun f : Subgroup.center A →* ℂˣ => f lifted)
      (eta.realization.centralCharacter_pullback pi hpi)).trans
        (congrArg eta.realization.centralCharacter hz)
  have hsame := congrArg (fun f : Subgroup.center A →* ℂˣ => f lifted)
    (OrdinaryIrreducibleCharacter.centralCharacter_eq_of_character_eq hc)
  intro hone
  exact hnegative ((hsame.trans hpull).symm.trans hone)

section Anchor
variable {G C Pair : Type} [Group G] [Finite G] [Group C]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))
  (p0 : Pair) (phi : C →* G) (hphi : Function.Injective phi)
  (B0 : Subgroup C) [Finite B0]
  (himage : B0.map phi = (B p0).map N.subtype)
  (act : C →* MulAut (U p0))
  (hlabel : ∀ c u, theta p0 (act c u) = theta p0 u)
  (hconj : ∀ c (u : U p0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U p0) : N) : G))
  (hJbase : ∀ b : B p0, inclusion (U p0) (theta p0) (j p0 b) = (b : N))

private abbrev rawAction :=
  OddDOriginalLiteralMultiplicityR55.originalAction
    N rho (U p0) (theta p0) phi act hlabel hconj

private def actualAnchor (chi : OrdinaryIrreducibleCharacter B0)
    (hone : characterInnerProduct chi.character
      (Representation.character ((rawAction N rho U theta p0 phi act hlabel hconj).comp B0.subtype)) = 1) :
    {x : Index N rho U B theta j // x.1 = p0} :=
  (OddDOriginalRationalCoordinatesR55.coordinates N rho U B theta j p0
    phi hphi B0 himage act hlabel hconj hJbase).symm
      ⟨Irr.ofOrdinary chi, by
        change characterInnerProduct chi.character _ ≠ 0
        rw [hone]
        exact one_ne_zero⟩

private def actualAmbientEquiv : B0 ≃* (B p0).map N.subtype :=
  (OddDOriginalRationalCoordinatesR55.subgroupEquiv N B p0 phi hphi B0 himage).trans
    ((B p0).equivMapOfInjective N.subtype Subtype.coe_injective)

private theorem actual_ambient_value (b : B0) :
    (actualAmbientEquiv N B p0 phi hphi B0 himage b : G) = phi b :=
  OddDOriginalRationalCoordinatesR55.subgroupEquiv_val N B p0 phi hphi B0 himage b

variable (chi : OrdinaryIrreducibleCharacter B0)
  (hone : characterInnerProduct chi.character
    (Representation.character ((rawAction N rho U theta p0 phi act hlabel hconj).comp B0.subtype)) = 1)

private theorem actual_anchor_character :
    OddDOriginalEnrichedStabilizerR55.ambientCharacter N rho U B theta j
      (actualAnchor N rho U B theta j p0 phi hphi B0 himage
        act hlabel hconj hJbase chi hone).val =
      VirtualFiberProduct.pullbackIrr
        (actualAmbientEquiv N B p0 phi hphi B0 himage).symm (Irr.ofOrdinary chi) := by
  apply Irr.ext
  intro b
  let e0 := OddDOriginalRationalCoordinatesR55.subgroupEquiv N B p0 phi hphi B0 himage
  let e1 := (B p0).equivMapOfInjective N.subtype Subtype.coe_injective
  exact (VirtualFiberProduct.pullbackIrr_apply e1.symm
      (VirtualFiberProduct.pullbackIrr e0.symm (Irr.ofOrdinary chi)) b).trans
    ((VirtualFiberProduct.pullbackIrr_apply e0.symm (Irr.ofOrdinary chi) (e1.symm b)).trans
      (VirtualFiberProduct.pullbackIrr_apply (e0.trans e1).symm (Irr.ofOrdinary chi) b).symm)

private theorem actual_anchor_faithful (z : Subgroup.center B0)
    (hscalar : ((rawAction N rho U theta p0 phi act hlabel hconj).comp B0.subtype) z =
      (-1 : ℂ) • (1 : Module.End ℂ
        (space (rho.realization.representation.comp N.subtype) (U p0) (theta p0)))) :
    (OddDOriginalEnrichedStabilizerR55.ambientCharacter N rho U B theta j
      (actualAnchor N rho U B theta j p0 phi hphi B0 himage
        act hlabel hconj hJbase chi hone).val).realization.centralCharacter
      (centerMapOfSurjective
        (actualAmbientEquiv N B p0 phi hphi B0 himage).toMonoidHom
        (actualAmbientEquiv N B p0 phi hphi B0 himage).surjective z) ≠ 1 := by
  have hocc : characterInnerProduct (Irr.ofOrdinary chi : B0 → ℂ)
      (Representation.character ((rawAction N rho U theta p0 phi act hlabel hconj).comp B0.subtype)) ≠ 0 := by
    change characterInnerProduct chi.character _ ≠ 0
    rw [hone]
    exact one_ne_zero
  have hneg := occurring_negative
    ((rawAction N rho U theta p0 phi act hlabel hconj).comp B0.subtype)
    (Irr.ofOrdinary chi) z hocc hscalar
  rw [actual_anchor_character N rho U B theta j p0 phi hphi B0 himage
    act hlabel hconj hJbase chi hone]
  exact transported_negative (actualAmbientEquiv N B p0 phi hphi B0 himage)
    (Irr.ofOrdinary chi) z hneg

/- Remaining source joins, deliberately NOT asserted as hypotheses/theorems:
1. In the public original caller, supply actual_anchor_faithful's z as the
   SAME zB centralPoint, and derive its scalar equation from R58
   original_scalar_action plus hnegative; hone must come from retained R54
   applied with R66 SAME-selected saturation. The resulting actual counting
   central point is exactly centerMapOfSurjective actualAmbientEquiv z.
   Its CCount value follows from actual_ambient_value and the original
   counting inclusion, separately from separation centralizer C/ESep.
2. Replace this fragment's abstract internal Pair/p0 with the refined carrier
   above populated from the exact R66 selected U/theta and original phi.
   Construct the equivariant map to the literal pair orbit; prove U/theta
   identities and descend R57 positivity/unique orbit. No new htotal/hcard/
   unique-orbit/irreducibility premise is permitted in the public caller.
-/
end Anchor
section BaseWitness
variable {G C Z0 : Type} [Group G] [Finite G] [Group C] [Group Z0]
  (N : Subgroup G) (rho : Irr G) (U0 : Subgroup N) (theta0 : Irr U0)
  (phi : C →* G) (act : C →* MulAut U0)
  (hconj : ∀ c (u : U0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U0) : N) : G))
  (B0 : Subgroup C) [Finite B0]
  (z : Z0 →* Subgroup.center B0) (lambda : Z0 →* ℂˣ) (d : ℕ)

/- One retained constituent is chosen once from the proved SAME projector
   multiplicity-free pair. All scalar and dimension fields are derived. -/
private structure OriginalBaseWitness where
  label : ∀ c u, theta0 (act c u) = theta0 u
  scalar : ∀ c : Z0,
    ((OddDOriginalLiteralMultiplicityR55.originalAction N rho U0 theta0 phi act
      label hconj).comp B0.subtype) (z c : B0) =
      (lambda c : ℂ) • (1 : Module.End ℂ
        (space (rho.realization.representation.comp N.subtype) U0 theta0))
  total : Module.finrank ℂ
    (space (rho.realization.representation.comp N.subtype) U0 theta0) = 2 * d
  constituent : OrdinaryIrreducibleCharacter B0
  multiplicity : characterInnerProduct constituent.character
    (Representation.character ((OddDOriginalLiteralMultiplicityR55.originalAction N rho U0 theta0 phi act
      label hconj).comp B0.subtype)) = 1
end BaseWitness

section SelectedBaseCertificate
open scoped commutatorElement
open Polynomial
open OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalCentralScalarR58 CentralQuotientFixedObstruction
open OddDOriginalDiagonalQuotientR57 OddDOriginalSpinRadicalThetaR58
open OddDOriginalSpinFamilyR58 OddDOriginalOrthogonalOddChainsR58

/- Exact imported private provider, confirmed by its retained full inventory.
   This resolves the stored theorem; its proof is not replayed here. -/
local macro "originalSelectedScalar" : term =>
  pure (Lean.mkCIdent
    "_private.Feit.OddDOriginalY1CaseBSaturationR66.0.Feit.OddDOriginalY1CaseBSaturationR66.original_scalar_action".toName)

variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

variable (rho : Irr G) (O : Set (ConjClasses G))
  (r : O → G) (hr : ∀ c, ConjClasses.mk (r c) = c.val)
  (s : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
  (Fc : ∀ c, Ac c →* Ac c)
  (hc : ∀ c, OriginalComponentInput (pc c) (Fc c))
  (c0 : O) (Drho : ℚ[X]) (Gamma : O → G → ℂ) (Y : O → ℂ)

local instance : Fintype O := Fintype.ofFinite O

variable
  (hTaylor : characterInnerProduct
    (fun g => ∑ c : O, (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
      star (Y c) * Gamma c g) rho =
        (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
  (hY : ∀ c, Y c = 1)
  (U : O → Subgroup G) (theta : ∀ c, Irr (U c))
  (ell : ∀ c, U c →* ℂˣ) (hTheta : ∀ c u, theta c u = (ell c u : ℂ))
  (opp : O ≃ O)
  (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (U c) (theta c))

variable (hs : 2 ≤ s)
  {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
  (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
  (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
  (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
  (hJordan : Drho * OH = OG * Dcusp * DA)

variable (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)

private def originalSelectedBaseWitness :
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : O → Subgroup N := fun c => (U c).subgroupOf N;
  let thetaN := thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val);
  let Wc := space (rho.realization.representation.comp N.subtype) (Uin selected.val) thetaN;
  ∀ {C H T : Type} [Group C] [Group H] [CommGroup T]
  (F : C →* C) (phi : F.eqLocus (MonoidHom.id C) →* G)
  (action : F.eqLocus (MonoidHom.id C) →* MulAut (Uin selected.val))
  (hconj : ∀ k (u : Uin selected.val),
    phi k * ((u : N) : G) * (phi k)⁻¹ = (((action k u : Uin selected.val) : N) : G))
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel j, (FH.prodMap FT) z = z)
  (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
  (hN : N = (spinImage j FH FT hf).comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hUbase : Uin selected.val =
    (originalU FH Ubar).map (spinIntoN j FH FT hf N model hN))
  (iC : C →* (H × T) ⧸ diagonalKernel j)
  (hmodelC : ∀ k : F.eqLocus (MonoidHom.id C), (model (phi k)).val = iC k)
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (Pbar : Subgroup H)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ) (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : OddDOriginalCentralizerThetaR58.OriginalCentralizerMatrixInput
    (j := j) (iC := iC) (lengths := lengths) (piK := piK) Xmatrix)
  (hformula : ∀ u : originalU FH Ubar,
    thetaN (baseRadicalMap j FH FT hf N model hN Uin selected.val Ubar hUbase u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C) (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0) (hdelta : ¬ ∀ i k, delta i = delta k)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C))) [B0.Normal] [Finite B0]
  (hTorus : ∀ k ∈ Z, ∃ t : T,
    iC k = QuotientGroup.mk' (diagonalKernel j) (1,t)),
  let zB := centralPartInclusion F Z hZ B0;
  let lambdaB := centralCharacter
    (F := F) (Z := Z) (B0 := B0) (phi := phi) model iC hmodelC hTorus rho;
  ∀
  (hcomm : ∀ u v : B0, ⁅u, v⁆ ∈ Subgroup.center B0)
  (hpair : ∀ u : B0, u ∉ Subgroup.center B0 →
    ∃ v : B0, ∃ z : centralPart F Z B0, (zB z : B0) = ⁅u, v⁆ ∧ lambdaB z ≠ 1)
  (hindex : (Subgroup.center B0).index = (2^(s-2))^2)
  (centralPoint : centralPart F Z B0)
  (hnegative : (lambdaB centralPoint : ℂ) = -1)
  (volumePoint : Subgroup.center B0)
  (hbase : (((zB centralPoint : B0) : F.eqLocus (MonoidHom.id C)) : C) = z0)
  (hvolume : (((volumePoint : B0) : F.eqLocus (MonoidHom.id C)) : C) = volume delta),
  OriginalBaseWitness N rho (Uin selected.val) thetaN phi action hconj B0 zB lambdaB (2^(s-2)) := by
  intro selected Uin thetaN Wc
  intro C H T instC instH instT F phi action hconj j FH FT hf model hN Ubar hUbase
    iC hmodelC S Fq K instS instDecS instFq instFiniteFq instK instAlg instAlgebraic
    lengths coeff hcoeff hodd Pbar piK piF rootCount x y scale hroot hj
    p instPrime instChar instPrimeAlg psi htwo Xmatrix hcentral hformula
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 instNormalB instFiniteB hTorus zB lambdaB hcomm hpair hindex
    centralPoint hnegative volumePoint hbase hvolume
  classical
  apply Classical.choice
  have hposN : 0 < Module.finrank ℂ Wc := by
    rw [finrank_space_eq rho.realization.representation N
      (U selected.val) (hUN selected.val) (theta selected.val)]
    exact selected.property
  letI : Nontrivial Wc := Module.nontrivial_of_finrank_pos hposN
  have hlabel := OddDOriginalCentralizerThetaR58.original_theta_invariant
    (j := j) (FH := FH) (FT := FT) (hf := hf)
    (N := N) (model := model) (hN := hN) (U := Uin) (p0 := selected.val)
    (Ubar := Ubar) (hUbase := hUbase) (FC := F) (phi := phi)
    (action := action) (hconj := hconj) (iC := iC) (hmodelC := hmodelC)
    (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd)
    (Pbar := Pbar) (piK := piK) (piF := piF) (r := rootCount)
    (x := x) (y := y) (scale := scale) (hroot := hroot)
    (hj := hj) (p := p) (psi := psi) (htwo := htwo)
    (theta := thetaN) (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula)
  let R := OddDOriginalLiteralMultiplicityR55.originalAction
    N rho (Uin selected.val) thetaN phi action hlabel hconj
  have hscalar : ∀ z : centralPart F Z B0,
      (R.comp B0.subtype) (zB z : B0) =
        (lambdaB z : ℂ) • (1 : Module.End ℂ Wc) :=
    originalSelectedScalar model iC hmodelC hTorus N rho (Uin selected.val)
      thetaN action hlabel hconj hZ
  have htotal : Module.finrank ℂ Wc = 2 * 2^(s-2) := by
    exact OddDOriginalY1CaseBSaturationR66.original_selected_case_b_saturation
      (rho := rho) (O := O) (r := r) (hr := hr)
      (s := s) (Ac := Ac) (pc := pc) (Fc := Fc)
      (hc := hc) (c0 := c0) (Drho := Drho) (Gamma := Gamma)
      (Y := Y) (hTaylor := hTaylor) (hY := hY) (U := U)
      (theta := theta) (ell := ell) (hTheta := hTheta) (opp := opp)
      (hGGGR := hGGGR) (hs := hs) (hCusp := hCusp) (hHook := hHook)
      (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH)
      (hJordan := hJordan) (N := N) (hUN := hUN) (C := C)
      (H := H) (T := T) (F := F) (phi := phi)
      (action := action) (hconj := hconj) (j := j) (FH := FH)
      (FT := FT) (hf := hf) (model := model) (hN := hN)
      (Ubar := Ubar) (hUbase := hUbase) (iC := iC) (hmodelC := hmodelC)
      (S := S) (Fq := Fq) (K := K) (lengths := lengths)
      (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd) (Pbar := Pbar)
      (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
      (y := y) (scale := scale) (hroot := hroot) (hj := hj)
      (p := p) (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix)
      (hcentral := hcentral) (hformula := hformula) (Z := Z) (hZ := hZ)
      (z0 := z0) (hz0 := hz0) (hz02 := hz02) (volume := volume)
      (delta := delta) (hdeltaEven := hdeltaEven) (hdelta := hdelta) (hF := hF)
      (hcommVolume := hcommVolume) (hLang := hLang) (B0 := B0) (hTorus := hTorus)
      (hcomm := hcomm) (hpair := hpair) (hindex := hindex) (centralPoint := centralPoint)
      (hnegative := hnegative) (volumePoint := volumePoint) (hbase := hbase) (hvolume := hvolume)
  obtain ⟨rB, chiB, psiB, hdchi, hdpsi, hne, hsum, hone, hpsi, hswap⟩ :=
    OddDOriginalCaseBMultiplicityOneR54.exists_original_multiplicity_free_pair
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B0 R zB lambdaB hscalar hcomm hpair (2^(s-2)) hindex
      centralPoint hnegative volumePoint hbase hvolume htotal
  exact ⟨{
    label := hlabel
    scalar := hscalar
    total := htotal
    constituent := chiB
    multiplicity := hone }⟩
end SelectedBaseCertificate

/- Transport the entire already-constructed base certificate across the
   literal base pair equality. Action, conjugation proof, scalar and the one
   constituent move together, so no second constituent is selected. -/
section RefinedBaseCertificate
variable {G C Z0 : Type} [Group G] [Finite G] [Group C] [Group Z0]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (phi : C →* G) (B0 : Subgroup C) [B0.Normal] [Finite B0]
  (z : Z0 →* Subgroup.center B0) (lambda : Z0 →* ℂˣ) (d : ℕ)

private structure BasePayload (pair : (L : Subgroup N) × Irr L) where
  action : C →* MulAut pair.1
  conjugation : ∀ c (u : pair.1),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((action c u : pair.1) : N) : G)
  certificate : OriginalBaseWitness N rho pair.1 pair.2 phi action conjugation B0 z lambda d

private def transportBasePayload {p q : (L : Subgroup N) × Irr L}
    (h : p = q) (w : BasePayload N rho phi B0 z lambda d p) :
    BasePayload N rho phi B0 z lambda d q := h ▸ w

private theorem transport_base_constituent {p q : (L : Subgroup N) × Irr L}
    (h : p = q) (w : BasePayload N rho phi B0 z lambda d p) :
    (transportBasePayload N rho phi B0 z lambda d h w).certificate.constituent =
      w.certificate.constituent := by
  subst q
  rfl

variable (U0 : Subgroup N) (theta0 : Irr U0) (act : C →* MulAut U0)
  (hconj : ∀ c (u : U0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U0) : N) : G))
  (w : OriginalBaseWitness N rho U0 theta0 phi act hconj B0 z lambda d)

private def refinedBasePayload : BasePayload N rho phi B0 z lambda d
    ⟨refinedUpper N U0 phi (refinedBase phi), refinedTheta N U0 theta0 phi (refinedBase phi)⟩ :=
  transportBasePayload N rho phi B0 z lambda d
    (refined_base_pair N U0 theta0 phi).symm ⟨act, hconj, w⟩

private theorem refined_base_same_constituent :
    (refinedBasePayload N rho phi B0 z lambda d U0 theta0 act hconj w).certificate.constituent =
      w.constituent :=
  transport_base_constituent N rho phi B0 z lambda d
    (refined_base_pair N U0 theta0 phi).symm ⟨act, hconj, w⟩

variable (hphi : Function.Injective phi) (hBN : B0.map phi ≤ N)

private def selectedActualAnchor :
    {x : Index N rho (refinedUpper N U0 phi) (refinedFinite N phi B0)
      (refinedTheta N U0 theta0 phi) (refinedJ N U0 theta0 phi act w.label hconj B0) //
      x.1 = refinedBase phi} :=
  let wb := refinedBasePayload N rho phi B0 z lambda d U0 theta0 act hconj w
  actualAnchor N rho (refinedUpper N U0 phi) (refinedFinite N phi B0)
    (refinedTheta N U0 theta0 phi) (refinedJ N U0 theta0 phi act w.label hconj B0)
    (refinedBase phi) phi hphi B0 (refined_finite_base_image N phi B0 hBN).symm
    wb.action wb.certificate.label wb.conjugation
    (refined_j_value N U0 theta0 phi act w.label hconj B0 (refinedBase phi))
    wb.certificate.constituent wb.certificate.multiplicity

private theorem selected_anchor_central_nontrivial (c0 : Z0)
    (hnegative : (lambda c0 : ℂ) = -1) :
    (OddDOriginalEnrichedStabilizerR55.ambientCharacter N rho
      (refinedUpper N U0 phi) (refinedFinite N phi B0) (refinedTheta N U0 theta0 phi)
      (refinedJ N U0 theta0 phi act w.label hconj B0)
      (selectedActualAnchor N rho phi B0 z lambda d U0 theta0 act hconj w hphi hBN).val).realization.centralCharacter
      (centerMapOfSurjective
        (actualAmbientEquiv N (refinedFinite N phi B0) (refinedBase phi) phi hphi B0
          (refined_finite_base_image N phi B0 hBN).symm).toMonoidHom
        (actualAmbientEquiv N (refinedFinite N phi B0) (refinedBase phi) phi hphi B0
          (refined_finite_base_image N phi B0 hBN).symm).surjective (z c0)) ≠ 1 := by
  let wb := refinedBasePayload N rho phi B0 z lambda d U0 theta0 act hconj w
  have hs :
      ((OddDOriginalLiteralMultiplicityR55.originalAction N rho
        (refinedUpper N U0 phi (refinedBase phi)) (refinedTheta N U0 theta0 phi (refinedBase phi))
        phi wb.action wb.certificate.label wb.conjugation).comp B0.subtype) (z c0 : B0) =
      (-1 : ℂ) • (1 : Module.End ℂ (space (rho.realization.representation.comp N.subtype)
        (refinedUpper N U0 phi (refinedBase phi)) (refinedTheta N U0 theta0 phi (refinedBase phi)))) := by
    simpa only [hnegative] using wb.certificate.scalar c0
  exact actual_anchor_faithful N rho (refinedUpper N U0 phi) (refinedFinite N phi B0)
    (refinedTheta N U0 theta0 phi) (refinedJ N U0 theta0 phi act w.label hconj B0)
    (refinedBase phi) phi hphi B0 (refined_finite_base_image N phi B0 hBN).symm
    wb.action wb.certificate.label wb.conjugation
    (refined_j_value N U0 theta0 phi act w.label hconj B0 (refinedBase phi))
    wb.certificate.constituent wb.certificate.multiplicity (z c0) hs
/- This is the exact value used by BOTH counting central points. It keeps
   the count-model map separate from C and its separation obstruction. -/
include hBN in
private theorem selected_anchor_center_value (c : Subgroup.center B0) :
    (((centerMapOfSurjective
      (actualAmbientEquiv N (refinedFinite N phi B0) (refinedBase phi) phi hphi B0
        (refined_finite_base_image N phi B0 hBN).symm).toMonoidHom
      (actualAmbientEquiv N (refinedFinite N phi B0) (refinedBase phi) phi hphi B0
        (refined_finite_base_image N phi B0 hBN).symm).surjective c :
        (refinedFinite N phi B0 (refinedBase phi)).map N.subtype)) : G) = phi (c : B0) :=
  actual_ambient_value N (refinedFinite N phi B0) (refinedBase phi) phi hphi B0
    (refined_finite_base_image N phi B0 hBN).symm (c : B0)

include hBN in
private theorem selected_anchor_count_value {CCount : Type*} [Group CCount]
    (i : G →* CCount) (c : Subgroup.center B0) :
    i (((centerMapOfSurjective
      (actualAmbientEquiv N (refinedFinite N phi B0) (refinedBase phi) phi hphi B0
        (refined_finite_base_image N phi B0 hBN).symm).toMonoidHom
      (actualAmbientEquiv N (refinedFinite N phi B0) (refinedBase phi) phi hphi B0
        (refined_finite_base_image N phi B0 hBN).symm).surjective c :
        (refinedFinite N phi B0 (refinedBase phi)).map N.subtype)) : G) = i (phi (c : B0)) :=
  congrArg i (selected_anchor_center_value N phi B0 hphi hBN c)

end RefinedBaseCertificate

/- Derive the finite-image containment from the SAME original Clifford
   normal form and original regular quotient. This avoids a new hBN premise
   in the final selected caller. No Clifford multiplication is reproved. -/
section OriginalFiniteImage
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
open OddDOriginalBoundaryCoordinatesR57 OddDOriginalCliffordExponentR58
variable {G C H T A : Type} [Group G] [Group C] [Group H] [CommGroup T] [Group A]
  {s : ℕ} (N : Subgroup G) (F : C →* C)
  (phi : F.eqLocus (MonoidHom.id C) →* G)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C)))
  (jH : Subgroup.center H →* T) (hjH : Function.Injective jH)
  (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel jH, (FH.prodMap FT) z = z)
  (model : G ≃* targetFixed (diagonalKernel jH) (FH.prodMap FT) hf)
  (hN : N = (spinImage jH FH FT hf).comap model.toMonoidHom)
  (iC : C →* (H × T) ⧸ diagonalKernel jH)
  (hmodel : ∀ c : F.eqLocus (MonoidHom.id C), (model (phi c)).val = iC c)
  (zH : Subgroup.center H) (z0 : C) (E : Subgroup C)
  (volume : (Fin (2*s) → ZMod 2) → C) (volumeH : (Fin (2*s) → ZMod 2) → H)
  (hcentre : iC z0 = spin jH (zH : H))
  (hvolume : ∀ v, (∑ k, v k) = 0 → iC (volume v) = spin jH (volumeH v))
  (cliff : H →* A) (minusOne : Subgroup.center A)
  (lengths : Fin (2*s) → ℕ) (generator : Fin (2*s) → A)
  (hClifford : OriginalCliffordInput zH z0 E volume volumeH cliff minusOne lengths generator)
  (hB0 : B0 = E.comap (F.eqLocus (MonoidHom.id C)).subtype)

include hjH hN hmodel hcentre hvolume hClifford hB0 in
private theorem finite_clifford_image_le_original_normal : B0.map phi ≤ N := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := hg
  have hcE : (c : C) ∈ E := by
    rw [hB0] at hc
    exact hc
  obtain ⟨sign, v, hv, hcv⟩ := hClifford.normal_form (c : C) hcE
  let a : H := (zH : H) ^ sign.toNat * volumeH v
  have hspin : iC (c : C) = spin jH a := by
    rw [hcv]
    dsimp only [a]
    simp only [map_mul, map_pow, hcentre, hvolume v hv]
  have ha : FH a = a := by
    apply spin_injective jH hjH
    change QuotientGroup.mk' (diagonalKernel jH) (FH a, 1) =
      QuotientGroup.mk' (diagonalKernel jH) (a, 1)
    have hp := (model (phi c)).property
    change quotientEndomorphism (diagonalKernel jH) (FH.prodMap FT) hf
      (model (phi c)).val = (model (phi c)).val at hp
    rw [hmodel, hspin] at hp
    change QuotientGroup.mk' (diagonalKernel jH) (FH a, FT 1) =
      QuotientGroup.mk' (diagonalKernel jH) (a, 1) at hp
    simpa only [map_one] using hp
  rw [hN]
  change model (phi c) ∈ spinImage jH FH FT hf
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Subtype.ext
  change spin jH a = (model (phi c)).val
  rw [hmodel, hspin]
end OriginalFiniteImage

/- Actual-centralizer inclusion dictionary only: iC must be the injective
   inclusion of C=E Z_T in the SAME regular algebraic quotient. The universal
   torus inclusion and Frobenius square below are established-model clauses;
   they are NOT licensed for arbitrary C/iC from an earlier abstract wrapper.
   Their original-source binding remains an explicit public-caller gate. -/
section OriginalTorusLift
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
variable {G C H T : Type} [Group G] [Group C] [Group H] [CommGroup T]
  (F : C →* C) (phi : F.eqLocus (MonoidHom.id C) →* G)
  (jH : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel jH, (FH.prodMap FT) z = z)
  (model : G ≃* targetFixed (diagonalKernel jH) (FH.prodMap FT) hf)
  (iC : C →* (H × T) ⧸ diagonalKernel jH)
  (hiC : Function.Injective iC)
  (hmodel : ∀ c : F.eqLocus (MonoidHom.id C), (model (phi c)).val = iC c)
  (hcov : ∀ c, iC (F c) = quotientEndomorphism (diagonalKernel jH) (FH.prodMap FT) hf (iC c))
  (hTorusRange : ∀ t : T, QuotientGroup.mk' (diagonalKernel jH) (1, t) ∈ iC.range)
  (Tnormal : Subgroup G)
  (hTnormal : Tnormal = (torusImage jH FH FT hf).comap model.toMonoidHom)

include hiC hmodel hcov hTorusRange hTnormal in
private theorem original_rational_torus_lift (g : G) (hg : g ∈ Tnormal) :
    ∃ c : F.eqLocus (MonoidHom.id C), phi c = g := by
  have hm : model g ∈ torusImage jH FH FT hf := by
    rw [hTnormal] at hg
    exact hg
  obtain ⟨t, ht⟩ := hm
  have hv : (model g).val = QuotientGroup.mk' (diagonalKernel jH) (1, (t : T)) :=
    (congrArg Subtype.val ht).symm
  obtain ⟨c, hc⟩ := hTorusRange (t : T)
  have hcF : F c = c := by
    apply hiC
    rw [hcov, hc]
    change QuotientGroup.mk' (diagonalKernel jH) (FH 1, FT (t : T)) =
      QuotientGroup.mk' (diagonalKernel jH) (1, (t : T))
    have htF : FT (t : T) = (t : T) := t.property
    rw [map_one, htF]
  refine ⟨⟨c, hcF⟩, ?_⟩
  apply model.injective
  apply Subtype.ext
  rw [hmodel, hc, hv]

include hiC hmodel hcov hTorusRange hTnormal in
private theorem original_torus_fixes_refined_base (g : G) (hg : g ∈ Tnormal) :
    g • refinedBase phi = refinedBase phi := by
  obtain ⟨c, rfl⟩ := original_rational_torus_lift F phi jH FH FT hf model iC hiC
    hmodel hcov hTorusRange Tnormal hTnormal g hg
  exact refined_base_fixed phi c
end OriginalTorusLift

/- Exact original R57 invocation on constructed refined families. The
   internal witness w and containment hBN are filled by the SAME-selected
   producer and Clifford-image theorem in the final public caller. The
   iCReg dictionary is restricted to the actual regular centralizer inclusion.
   This is still private assembly, not an arbitrary public outcome certificate. -/
section ActualRefinedApplication
open scoped commutatorElement
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54
variable {G C Z0 : Type} [Group G] [Finite G] [Group C] [Group Z0] {s : ℕ}
  (N : Subgroup G) [N.Normal] (rho : Irr G) (U0 : Subgroup N) (theta0 : Irr U0)
  (F : C →* C) (phi : F.eqLocus (MonoidHom.id C) →* G) (hphi : Function.Injective phi)
  (act : F.eqLocus (MonoidHom.id C) →* MulAut U0)
  (hconj : ∀ c (u : U0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((act c u : U0) : N) : G))
  (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2*s) → ZMod 2) → C) (delta : Fin (2*s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0) (hdelta : ¬ ∀ i k, delta i = delta k)
  (hF : ∀ v, (∑ i, v i) = 0 → F (volume v) = z0 ^ (dot delta v).val * volume v)
  (hcommVolume : ∀ v v', (∑ i, v i) = 0 → (∑ i, v' i) = 0 →
    ⁅volume v, volume v'⁆ = z0 ^ (dot v v').val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C))) [B0.Normal] [Finite B0]
  (z : Z0 →* Subgroup.center B0) (lambda : Z0 →* ℂˣ)
  (hcomm : ∀ u v : B0, ⁅u, v⁆ ∈ Subgroup.center B0)
  (hpair : ∀ u : B0, u ∉ Subgroup.center B0 →
    ∃ v : B0, ∃ c : Z0, (z c : B0) = ⁅u,v⁆ ∧ lambda c ≠ 1)
  (hindex : (Subgroup.center B0).index = (2^(s-2))^2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1) (h : Subgroup.center B0)
  (hbase : (((z c0 : B0) : F.eqLocus (MonoidHom.id C)) : C) = z0)
  (hvolume : (((h : B0) : F.eqLocus (MonoidHom.id C)) : C) = volume delta)
  (w : OriginalBaseWitness N rho U0 theta0 phi act hconj B0 z lambda (2^(s-2)))
  (hBN : B0.map phi ≤ N)

local notation "RP" => RefinedPair phi
local notation "UP" => refinedUpper N U0 phi
local notation "BP" => refinedFinite N phi B0
local notation "TH" => refinedTheta N U0 theta0 phi
local notation "JP" => refinedJ N U0 theta0 phi act (OriginalBaseWitness.label w) hconj B0
local notation "PBASE" => refinedBase phi
local notation "EU" => refinedUpperMove N U0 phi act
local notation "EB" => refinedFiniteMove N phi hphi B0 hBN
local notation "HU" => refined_upper_move_value N U0 phi act hconj
local notation "HJ" => refined_j_move (N := N) (U0 := U0) (theta0 := theta0)
  (phi := phi) (act := act) (hlabel := OriginalBaseWitness.label w) (hconj := hconj)
  (hphi := hphi) (B0 := B0) (hBN := hBN)
local notation "HTH" => refined_theta_move N U0 theta0 phi act (OriginalBaseWitness.label w)
local notation "HB" => refined_finite_move_value N phi hphi B0 hBN
local notation "XA" => Subtype.val
  (selectedActualAnchor N rho phi B0 z lambda (2^(s-2)) U0 theta0 act hconj w hphi hBN)

include hphi hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hcomm hpair hindex hnegative hbase hvolume w hBN in
private theorem actual_refined_regular_embedding_case_B [IsMulCommutative (G ⧸ N)]
    {HReg TReg : Type} [Group HReg] [CommGroup TReg]
    (jReg : Subgroup.center HReg →* TReg) (FHReg : HReg →* HReg) (FTReg : TReg →* TReg)
    (zReg omegaReg : Subgroup.center HReg)
    (hzReg : zReg ≠ 1) (hzzReg : zReg * zReg = 1)
    (hwReg : omegaReg ≠ 1) (hwzReg : omegaReg ≠ zReg)
    (hwordsReg : Function.Surjective (OddDOriginalDiagonalQuotientR57.centreWord zReg omegaReg))
    (hHzReg : FHReg (zReg : HReg) = zReg)
    (hHwReg : FHReg (omegaReg : HReg) = omegaReg)
    (hTzReg : FTReg (jReg zReg) = jReg zReg)
    (hTwReg : FTReg (jReg omegaReg) = jReg omegaReg)
    (hLangHReg : ∀ a : HReg, ∃ b : HReg, FHReg b * b⁻¹ = a)
    (hLangTReg : ∀ a : TReg, ∃ b : TReg, FTReg b * b⁻¹ = a)
    (modelReg : G ≃* CentralQuotientFixedObstruction.targetFixed
      (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (FHReg.prodMap FTReg)
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg))
    (hNReg : N = (OddDOriginalDiagonalQuotientR57.spinImage jReg FHReg FTReg
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comap modelReg.toMonoidHom)
    (iCReg : C →* (HReg × TReg) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)
    (hiCReg : Function.Injective iCReg)
    (hmodelCReg : ∀ c : F.eqLocus (MonoidHom.id C), (modelReg (phi c)).val = iCReg c)
    (hcovCReg : ∀ c, iCReg (F c) = CentralQuotientFixedObstruction.quotientEndomorphism
      (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (FHReg.prodMap FTReg)
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg) (iCReg c))
    (hTorusRangeReg : ∀ t : TReg,
      QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (1,t) ∈ iCReg.range)
    {CCount : Type*} [Group CCount] {sCount : ℕ}
    (FCount : CCount →* CCount) (ZCount : Subgroup CCount) (hZCount : ZCount ≤ Subgroup.center CCount)
    (KCount : Subgroup CCount) (z0Count : CCount)
    (volumeCount : (Fin (2 * sCount) → ZMod 2) → CCount)
    (deltaCount : Fin (2 * sCount) → ZMod 2)
    (hdeltaEvenCount : (∑ k, deltaCount k) = 0)
    (hFCount : ∀ v, (∑ k, v k) = 0 →
      FCount (volumeCount v) = z0Count ^ (dot deltaCount v).val * volumeCount v)
    (hcommCount : ∀ v w, (∑ k, v k) = 0 → (∑ k, w k) = 0 →
      ⁅volumeCount v, volumeCount w⁆ = z0Count ^ (dot v w).val)
    (i : G →* CCount) (hi : Function.Injective i)
    (q : G →* OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)
    (hqReg : q = (OddDOriginalDiagonalQuotientR57.boundary jReg FHReg FTReg
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comp modelReg.toMonoidHom)
    (hcoord : ∀ g, move N rho UP BP TH JP EU EB HU HJ HTH g XA = XA →
      ∃ v : Fin (2 * sCount) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ ZCount, i g = volumeCount v * z)
    (obstruction : KCount →* (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg))
    (hboundary : ∀ g (v : Fin (2 * sCount) → ZMod 2), (∑ k, v k) = 0 →
      ∀ z ∈ ZCount, i g = volumeCount v * z → ∀ a : KCount,
        (a : CCount) = FCount (volumeCount v) * (volumeCount v)⁻¹ → q g = obstruction a)
    (hbaseCountOriginal : i (phi ((z c0 : B0) : F.eqLocus (MonoidHom.id C))) = z0Count)
    (hvolumeCountOriginal : i (phi ((h : B0) : F.eqLocus (MonoidHom.id C))) = volumeCount deltaCount)
    (T : Subgroup G)
    (hTReg : T = (OddDOriginalDiagonalQuotientR57.torusImage jReg FHReg FTReg
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comap modelReg.toMonoidHom)
    {AComp OComp JComp ZComp DComp : Type*}
    [Group AComp] [Group ZComp] [Group DComp]
    [MulAction AComp (OComp × OComp × JComp)]
    (kComp gComp : AComp) (graphComp : OComp → OComp) (dualComp : JComp → JComp)
    (oddComp : Bool) (cusp : OComp) (staircase : JComp)
    (hcoordinates : Function.Bijective
      (OddDOriginalComponentTwistsR55.componentWord kComp gComp))
    (hkComp : ∀ (u v : OComp) (t : JComp),
      kComp • (u, v, t) = (graphComp u, graphComp v, t))
    (hgComp : ∀ (u v : OComp) (t : JComp), gComp • (u, v, t) =
      (if oddComp then graphComp v else v, u, dualComp t))
    (hcusp : graphComp cusp = cusp) (hstaircase : dualComp staircase = staircase)
    (iota : ZComp →* DComp) (FComp : MulAut DComp) (semi : DComp)
    (lineEquiv : ZComp ≃* (G ⧸ N →* ℂˣ))
    (scalar : AComp →* ZComp) (representative : AComp → DComp)
    (character : DComp → (OComp × OComp × JComp) → Irr G)
    (hfixedComp : ∀ a, FComp (representative a) = representative a)
    (hrepresentative : ∀ a,
      representative a * semi * (representative a)⁻¹ = iota (scalar a) * semi)
    (hconjugation : ∀ a, FComp (representative a) = representative a → ∀ label,
      character (representative a * semi * (representative a)⁻¹) (a • label) =
        character semi label)
    (hcentralComp : ∀ z label g,
      character (iota z * semi) label g =
        (lineEquiv z (QuotientGroup.mk' N g) : ℂ) * character semi label g)
    (hclass : ∀ z label,
      (character semi label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)) =
        character semi label → ∃ u : DComp, u * (iota z * semi) * u⁻¹ = semi)
    (hscalarNormalForm : ∀ z : ZComp,
      (∃ u : DComp, u * (iota z * semi) * u⁻¹ = semi) → ∃ a : AComp, scalar a = z)
    (hscalarInjective : Function.Injective scalar)
    (hcharacter : character semi (cusp, cusp, staircase) = rho)
    (ESep : Subgroup C)
    (hE : ∀ v, (∑ k, v k) = 0 → volume v ∈ ESep)
    (hB0 : B0 = ESep.comap (F.eqLocus (MonoidHom.id C)).subtype)
    (epsilon : (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)) (hepsilon : epsilon ≠ 1)
    (hboundarySep : ∀ c : F.eqLocus (MonoidHom.id C),
      ∀ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 →
      ∀ z ∈ Z, (c : C) = volume v * z → q (phi c) = epsilon ^ (dot delta v).val)
    (hcoordSep : ∀ c : F.eqLocus (MonoidHom.id C),
      ∃ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ Z, (c : C) = volume v * z) :
    ∀ chi : Packet N rho, ∃ p : RP,
      Representation.character
        ((representation chi.down.val.realization.representation (UP p) (TH p)).comp (JP p)) ≠ 0 ∧
      (∀ q : RP,
        (Representation.character
          ((representation chi.down.val.realization.representation (UP q) (TH q)).comp (JP q)) ≠ 0 ↔
          ∃ n : N, (n : G) • p = q)) ∧
      (∀ q : RP,
        Representation.character
          ((representation chi.down.val.realization.representation (UP q) (TH q)).comp (JP q)) ≠ 0 →
        Representation.IsIrreducible
          (representation chi.down.val.realization.representation (UP q) (TH q))) := by
  let wb := refinedBasePayload N rho phi B0 z lambda (2^(s-2)) U0 theta0 act hconj w
  have hpos : 0 < Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      (UP PBASE) (TH PBASE)) := by
    rw [wb.certificate.total]
    positivity
  letI : Nontrivial (space (rho.realization.representation.comp N.subtype)
      (UP PBASE) (TH PBASE)) := Module.nontrivial_of_finrank_pos hpos
  let e := actualAmbientEquiv N BP PBASE phi hphi B0
    (refined_finite_base_image N phi B0 hBN).symm
  let c0Count := centerMapOfSurjective e.toMonoidHom e.surjective (z c0)
  let hCount := centerMapOfSurjective e.toMonoidHom e.surjective h
  have hfaith := selected_anchor_central_nontrivial
    N rho phi B0 z lambda (2^(s-2)) U0 theta0 act hconj w hphi hBN c0 hnegative
  have hbaseCount : i ((c0Count : (BP PBASE).map N.subtype) : G) = z0Count := by
    change i (((centerMapOfSurjective e.toMonoidHom e.surjective (z c0) :
      (BP PBASE).map N.subtype)) : G) = z0Count
    rw [selected_anchor_count_value N phi B0 hphi hBN i (z c0)]
    exact hbaseCountOriginal
  have hvolumeCount : i ((hCount : (BP PBASE).map N.subtype) : G) = volumeCount deltaCount := by
    change i (((centerMapOfSurjective e.toMonoidHom e.surjective h :
      (BP PBASE).map N.subtype)) : G) = volumeCount deltaCount
    rw [selected_anchor_count_value N phi B0 hphi hBN i h]
    exact hvolumeCountOriginal
  have hfixBase : ∀ t ∈ T, t • XA.1 = XA.1 := by
    intro t ht
    rw [(selectedActualAnchor N rho phi B0 z lambda (2^(s-2))
      U0 theta0 act hconj w hphi hBN).property]
    exact original_torus_fixes_refined_base F phi jReg FHReg FTReg
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)
      modelReg iCReg hiCReg hmodelCReg hcovCReg hTorusRangeReg T hTReg t ht
  exact OddDOriginalRegularEmbeddingCaseBR57.original_regular_embedding_case_B
    N rho UP BP TH JP PBASE F phi hphi wb.action wb.certificate.label wb.conjugation
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda wb.certificate.scalar hcomm hpair (2^(s-2)) hindex c0 hnegative h hbase hvolume
    wb.certificate.total (refined_finite_base_image N phi B0 hBN).symm
    (refined_j_value N U0 theta0 phi act w.label hconj B0 PBASE)
    EU EB HU HJ HTH HB (refined_base_fixed phi) (refined_base_orbit phi)
    jReg FHReg FTReg zReg omegaReg hzReg hzzReg hwReg hwzReg hwordsReg
    hHzReg hHwReg hTzReg hTwReg hLangHReg hLangTReg modelReg hNReg XA
    FCount ZCount hZCount KCount z0Count volumeCount deltaCount hdeltaEvenCount hFCount hcommCount
    i hi q hqReg hcoord obstruction hboundary c0Count hCount hfaith hbaseCount hvolumeCount
    T hTReg hfixBase kComp gComp graphComp dualComp oddComp cusp staircase
    hcoordinates hkComp hgComp hcusp hstaircase iota FComp semi lineEquiv scalar representative
    character hfixedComp hrepresentative hconjugation hcentralComp hclass hscalarNormalForm
    hscalarInjective hcharacter ESep hE hB0 epsilon hepsilon hboundarySep
    (fun n hn => refined_base_lift phi (n : G) hn) hcoordSep
end ActualRefinedApplication

/- Private final consequence on the SAME GIVEN character and literal pair.
Its certificates are internal outputs of the actual R57/descent and R67
selected transport calls; they are not additional public hypotheses. -/
private theorem original_given_literal_consequence
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (rho : Irr G) (U0 : Subgroup N) (theta0 : Irr U0) (chi : Irr N)
    (hliteral : ∃ p : LiteralPair N U0 theta0,
      0 < Module.finrank ℂ (space chi.realization.representation
        (literalUpper N U0 theta0 p) (literalTheta N U0 theta0 p)) ∧
      (∀ q : LiteralPair N U0 theta0,
        (0 < Module.finrank ℂ (space chi.realization.representation
          (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q)) ↔
            ∃ n : N, (n : G) • p = q)) ∧
      (∀ q : LiteralPair N U0 theta0,
        0 < Module.finrank ℂ (space chi.realization.representation
          (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q)) →
        Representation.IsIrreducible (representation chi.realization.representation
          (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q))))
    (xi : Irr N) (gGiven : G)
    (hxi : Irr.LiesAbove N.subtype xi rho)
    (hthetaXi : Irr.LiesAbove U0.subtype theta0 xi)
    (hGiven : Irr.automorphism (MulAut.conjNormal gGiven) xi = chi)
    (hpos : 0 < Module.finrank ℂ (space chi.realization.representation
      (U0.map (MulAut.conjNormal gGiven).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal gGiven).subgroupMap U0).symm theta0))) :
    ∃ xi : Irr N, ∃ gGiven : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove U0.subtype theta0 xi ∧
    Irr.automorphism (MulAut.conjNormal gGiven) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      (U0.map (MulAut.conjNormal gGiven).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal gGiven).subgroupMap U0).symm theta0)) ∧
    Representation.IsIrreducible (representation chi.realization.representation
      (U0.map (MulAut.conjNormal gGiven).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal gGiven).subgroupMap U0).symm theta0)) ∧
    ∀ q : LiteralPair N U0 theta0,
      (0 < Module.finrank ℂ (space chi.realization.representation
        (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q)) ↔
        ∃ n : N, (n : G) • (QuotientGroup.mk gGiven : LiteralPair N U0 theta0) = q) := by
  classical
  let pLiteral := hliteral.choose
  have hLiteralData := hliteral.choose_spec
  have hpLiteral := hLiteralData.1
  have hOrbit := hLiteralData.2.1
  have hAllIrreducible := hLiteralData.2.2
  let qGiven : LiteralPair N U0 theta0 := QuotientGroup.mk gGiven
  have hqGiven : 0 < Module.finrank ℂ (space chi.realization.representation
      (literalUpper N U0 theta0 qGiven)
      (literalTheta N U0 theta0 qGiven)) := hpos
  have hIrreducible := hAllIrreducible qGiven hqGiven
  let nGiven := ((hOrbit qGiven).mp hqGiven).choose
  have hnGiven := ((hOrbit qGiven).mp hqGiven).choose_spec
  have hOrbitGiven :
    ∀ q : LiteralPair N U0 theta0,
      (0 < Module.finrank ℂ (space chi.realization.representation
        (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q)) ↔
        ∃ n : N, (n : G) • (QuotientGroup.mk gGiven : LiteralPair N U0 theta0) = q) := by
    intro q
    constructor
    · intro hq
      let n := ((hOrbit q).mp hq).choose
      have hn := ((hOrbit q).mp hq).choose_spec
      refine ⟨n * nGiven⁻¹, ?_⟩
      change ((n : G) * (nGiven : G)⁻¹) • qGiven = q
      rw [← hnGiven, mul_smul, inv_smul_smul]
      exact hn
    · rintro ⟨n, hn⟩
      apply (hOrbit q).mpr
      refine ⟨n * nGiven, ?_⟩
      change ((n : G) * (nGiven : G)) • pLiteral = q
      rw [mul_smul, hnGiven]
      exact hn
  exact (show
  ∃ xi : Irr N, ∃ gGiven : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove U0.subtype theta0 xi ∧
    Irr.automorphism (MulAut.conjNormal gGiven) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      (U0.map (MulAut.conjNormal gGiven).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal gGiven).subgroupMap U0).symm theta0)) ∧
    Representation.IsIrreducible (representation chi.realization.representation
      (U0.map (MulAut.conjNormal gGiven).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal gGiven).subgroupMap U0).symm theta0)) ∧
    ∀ q : LiteralPair N U0 theta0,
      (0 < Module.finrank ℂ (space chi.realization.representation
        (literalUpper N U0 theta0 q) (literalTheta N U0 theta0 q)) ↔
        ∃ n : N, (n : G) • (QuotientGroup.mk gGiven : LiteralPair N U0 theta0) = q)
    from ⟨xi, gGiven, hxi, hthetaXi, hGiven, hpos, hIrreducible, hOrbitGiven⟩)

/- Public original SAME-selected/GIVEN-chi Case B consumer. All selected
   witnesses, finite containment, projector and anchor data are constructed.
   The centralizer/Clifford/count/regular-embedding/component dictionaries
   retain their precise actual-model interpretation and source qualifications.
   Full means the normalizer character stabilizer IN N, not an outer actor. -/
section OriginalSelectedGivenCaller
open scoped commutatorElement
open Polynomial
open OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalCentralScalarR58 CentralQuotientFixedObstruction
open OddDOriginalDiagonalQuotientR57 OddDOriginalSpinRadicalThetaR58
open OddDOriginalSpinFamilyR58 OddDOriginalOrthogonalOddChainsR58
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54

variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

variable (rho : Irr G) (O : Set (ConjClasses G))
  (r : O → G) (hr : ∀ c, ConjClasses.mk (r c) = c.val)
  (s : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
  (Fc : ∀ c, Ac c →* Ac c)
  (hc : ∀ c, OriginalComponentInput (pc c) (Fc c))
  (c0 : O) (Drho : ℚ[X]) (Gamma : O → G → ℂ) (Y : O → ℂ)

local instance : Fintype O := Fintype.ofFinite O

variable
  (hTaylor : characterInnerProduct
    (fun g => ∑ c : O, (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
      star (Y c) * Gamma c g) rho =
        (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
  (hY : ∀ c, Y c = 1)
  (U : O → Subgroup G) (theta : ∀ c, Irr (U c))
  (ell : ∀ c, U c →* ℂˣ) (hTheta : ∀ c u, theta c u = (ell c u : ℂ))
  (opp : O ≃ O)
  (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (U c) (theta c))

variable (hs : 2 ≤ s)
  {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
  (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
  (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
  (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
  (hJordan : Drho * OH = OG * Dcusp * DA)

variable (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)

theorem original_y1_same_selected_case_b_given_projector [IsMulCommutative (G ⧸ N)] :
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : O → Subgroup N := fun c => (U c).subgroupOf N;
  let thetaN := thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val);
  let Wc := space (rho.realization.representation.comp N.subtype) (Uin selected.val) thetaN;
  ∀ {C H T : Type} [Group C] [Group H] [CommGroup T]
  (F : C →* C) (phi : F.eqLocus (MonoidHom.id C) →* G)
  (action : F.eqLocus (MonoidHom.id C) →* MulAut (Uin selected.val))
  (hconj : ∀ k (u : Uin selected.val),
    phi k * ((u : N) : G) * (phi k)⁻¹ = (((action k u : Uin selected.val) : N) : G))
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel j, (FH.prodMap FT) z = z)
  (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
  (hN : N = (spinImage j FH FT hf).comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hUbase : Uin selected.val =
    (originalU FH Ubar).map (spinIntoN j FH FT hf N model hN))
  (iC : C →* (H × T) ⧸ diagonalKernel j)
  (hmodelC : ∀ k : F.eqLocus (MonoidHom.id C), (model (phi k)).val = iC k)
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (Pbar : Subgroup H)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ) (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : OddDOriginalCentralizerThetaR58.OriginalCentralizerMatrixInput
    (j := j) (iC := iC) (lengths := lengths) (piK := piK) Xmatrix)
  (hformula : ∀ u : originalU FH Ubar,
    thetaN (baseRadicalMap j FH FT hf N model hN Uin selected.val Ubar hUbase u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C) (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0) (hdelta : ¬ ∀ i k, delta i = delta k)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C))) [B0.Normal] [Finite B0]
  (hTorus : ∀ k ∈ Z, ∃ t : T,
    iC k = QuotientGroup.mk' (diagonalKernel j) (1,t)),
  let zB := centralPartInclusion F Z hZ B0;
  let lambdaB := centralCharacter
    (F := F) (Z := Z) (B0 := B0) (phi := phi) model iC hmodelC hTorus rho;
  ∀
  (hcomm : ∀ u v : B0, ⁅u, v⁆ ∈ Subgroup.center B0)
  (hpair : ∀ u : B0, u ∉ Subgroup.center B0 →
    ∃ v : B0, ∃ z : centralPart F Z B0, (zB z : B0) = ⁅u, v⁆ ∧ lambdaB z ≠ 1)
  (hindex : (Subgroup.center B0).index = (2^(s-2))^2)
  (centralPoint : centralPart F Z B0)
  (hnegative : (lambdaB centralPoint : ℂ) = -1)
  (volumePoint : Subgroup.center B0)
  (hbase : (((zB centralPoint : B0) : F.eqLocus (MonoidHom.id C)) : C) = z0)
  (hvolume : (((volumePoint : B0) : F.eqLocus (MonoidHom.id C)) : C) = volume delta),
  ∀ {ACliff : Type} [Group ACliff]
  (hphi : Function.Injective phi)
  (zH : Subgroup.center H) (ESep : Subgroup C)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (hcentre : iC z0 = OddDOriginalBoundaryCoordinatesR57.spin j (zH : H))
  (hvolumeH : ∀ v, (∑ k, v k) = 0 →
    iC (volume v) = OddDOriginalBoundaryCoordinatesR57.spin j (volumeH v))
  (cliff : H →* ACliff) (minusOne : Subgroup.center ACliff)
  (blockIndex : Fin (2*s) ≃ S) (generator : Fin (2*s) → ACliff)
  (hClifford : OddDOriginalCliffordExponentR58.OriginalCliffordInput zH z0 ESep
    volume volumeH cliff minusOne (fun i => lengths (blockIndex i)) generator)
  (hE : ∀ v, (∑ k, v k) = 0 → volume v ∈ ESep)
  (hB0 : B0 = ESep.comap (F.eqLocus (MonoidHom.id C)).subtype)
  (hiC : Function.Injective iC)
  (hcovC : ∀ c, iC (F c) = CentralQuotientFixedObstruction.quotientEndomorphism
    (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (FH.prodMap FT) hf (iC c))
  (hTorusRange : ∀ t : T,
    QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (1,t) ∈ iC.range),
  let w := originalSelectedBaseWitness
    (rho := rho) (O := O) (r := r) (hr := hr)
    (s := s) (Ac := Ac) (pc := pc) (Fc := Fc)
    (hc := hc) (c0 := c0) (Drho := Drho) (Gamma := Gamma)
    (Y := Y) (hTaylor := hTaylor) (hY := hY) (U := U)
    (theta := theta) (ell := ell) (hTheta := hTheta) (opp := opp)
    (hGGGR := hGGGR) (hs := hs) (hCusp := hCusp) (hHook := hHook)
    (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH)
    (hJordan := hJordan) (N := N) (hUN := hUN) (C := C)
    (H := H) (T := T) (F := F) (phi := phi)
    (action := action) (hconj := hconj) (j := j) (FH := FH)
    (FT := FT) (hf := hf) (model := model) (hN := hN)
    (Ubar := Ubar) (hUbase := hUbase) (iC := iC) (hmodelC := hmodelC)
    (S := S) (Fq := Fq) (K := K) (lengths := lengths)
    (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd) (Pbar := Pbar)
    (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
    (y := y) (scale := scale) (hroot := hroot) (hj := hj)
    (p := p) (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix)
    (hcentral := hcentral) (hformula := hformula) (Z := Z) (hZ := hZ)
    (z0 := z0) (hz0 := hz0) (hz02 := hz02) (volume := volume)
    (delta := delta) (hdeltaEven := hdeltaEven) (hdelta := hdelta) (hF := hF)
    (hcommVolume := hcommVolume) (hLang := hLang) (B0 := B0) (hTorus := hTorus)
    (hcomm := hcomm) (hpair := hpair) (hindex := hindex) (centralPoint := centralPoint)
    (hnegative := hnegative) (volumePoint := volumePoint) (hbase := hbase) (hvolume := hvolume);
  let hBN := finite_clifford_image_le_original_normal
    (N := N) (F := F) (phi := phi) (B0 := B0) (jH := j) (hjH := hj)
    (FH := FH) (FT := FT) (hf := hf) (model := model) (hN := hN)
    (iC := iC) (hmodel := hmodelC) (zH := zH) (z0 := z0) (E := ESep)
    (volume := volume) (volumeH := volumeH) (hcentre := hcentre) (hvolume := hvolumeH)
    (cliff := cliff) (minusOne := minusOne) (lengths := fun i => lengths (blockIndex i))
    (generator := generator) (hClifford := hClifford) (hB0 := hB0);
  let RP := RefinedPair phi;
  let UP := refinedUpper N (Uin selected.val) phi;
  let BP := refinedFinite N phi B0;
  let TH := refinedTheta N (Uin selected.val) thetaN phi;
  let JP := refinedJ N (Uin selected.val) thetaN phi action w.label hconj B0;
  let EU := refinedUpperMove N (Uin selected.val) phi action;
  let EB := refinedFiniteMove N phi hphi B0 hBN;
  let HU := refined_upper_move_value N (Uin selected.val) phi action hconj;
  let HJ := refined_j_move (N := N) (U0 := Uin selected.val) (theta0 := thetaN)
    (phi := phi) (act := action) (hlabel := w.label) (hconj := hconj)
    (hphi := hphi) (B0 := B0) (hBN := hBN);
  let HTH := refined_theta_move N (Uin selected.val) thetaN phi action w.label;
  let XA := (selectedActualAnchor N rho phi B0 zB lambdaB (2^(s-2))
    (Uin selected.val) thetaN action hconj w hphi hBN).val;
  ∀
    (omegaReg : Subgroup.center H)
    (hzReg : zH ≠ 1) (hzzReg : zH * zH = 1)
    (hwReg : omegaReg ≠ 1) (hwzReg : omegaReg ≠ zH)
    (hwordsReg : Function.Surjective (OddDOriginalDiagonalQuotientR57.centreWord zH omegaReg))
    (hHzReg : FH (zH : H) = zH)
    (hHwReg : FH (omegaReg : H) = omegaReg)
    (hTzReg : FT (j zH) = j zH)
    (hTwReg : FT (j omegaReg) = j omegaReg)
    (hLangHReg : ∀ a : H, ∃ b : H, FH b * b⁻¹ = a)
    (hLangTReg : ∀ a : T, ∃ b : T, FT b * b⁻¹ = a)
    {CCount : Type*} [Group CCount] {sCount : ℕ}
    (FCount : CCount →* CCount) (ZCount : Subgroup CCount) (hZCount : ZCount ≤ Subgroup.center CCount)
    (KCount : Subgroup CCount) (z0Count : CCount)
    (volumeCount : (Fin (2 * sCount) → ZMod 2) → CCount)
    (deltaCount : Fin (2 * sCount) → ZMod 2)
    (hdeltaEvenCount : (∑ k, deltaCount k) = 0)
    (hFCount : ∀ v, (∑ k, v k) = 0 →
      FCount (volumeCount v) = z0Count ^ (dot deltaCount v).val * volumeCount v)
    (hcommCount : ∀ v w, (∑ k, v k) = 0 → (∑ k, w k) = 0 →
      ⁅volumeCount v, volumeCount w⁆ = z0Count ^ (dot v w).val)
    (i : G →* CCount) (hi : Function.Injective i)
    (q : G →* OddDOriginalDiagonalQuotientR57.diagonalKernel j)
    (hqReg : q = (OddDOriginalDiagonalQuotientR57.boundary j FH FT
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed j FH FT zH omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comp model.toMonoidHom)
    (hcoord : ∀ g, move N rho UP BP TH JP EU EB HU HJ HTH g XA = XA →
      ∃ v : Fin (2 * sCount) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ zB ∈ ZCount, i g = volumeCount v * zB)
    (obstruction : KCount →* (OddDOriginalDiagonalQuotientR57.diagonalKernel j))
    (hboundary : ∀ g (v : Fin (2 * sCount) → ZMod 2), (∑ k, v k) = 0 →
      ∀ zB ∈ ZCount, i g = volumeCount v * zB → ∀ a : KCount,
        (a : CCount) = FCount (volumeCount v) * (volumeCount v)⁻¹ → q g = obstruction a)
    (hbaseCountOriginal : i (phi ((zB centralPoint : B0) : F.eqLocus (MonoidHom.id C))) = z0Count)
    (hvolumeCountOriginal : i (phi ((volumePoint : B0) : F.eqLocus (MonoidHom.id C))) = volumeCount deltaCount)
    (Tnormal : Subgroup G)
    (hTReg : Tnormal = (OddDOriginalDiagonalQuotientR57.torusImage j FH FT
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed j FH FT zH omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comap model.toMonoidHom)
    {AComp OComp JComp ZComp DComp : Type*}
    [Group AComp] [Group ZComp] [Group DComp]
    [MulAction AComp (OComp × OComp × JComp)]
    (kComp gComp : AComp) (graphComp : OComp → OComp) (dualComp : JComp → JComp)
    (oddComp : Bool) (cusp : OComp) (staircase : JComp)
    (hcoordinates : Function.Bijective
      (OddDOriginalComponentTwistsR55.componentWord kComp gComp))
    (hkComp : ∀ (u v : OComp) (t : JComp),
      kComp • (u, v, t) = (graphComp u, graphComp v, t))
    (hgComp : ∀ (u v : OComp) (t : JComp), gComp • (u, v, t) =
      (if oddComp then graphComp v else v, u, dualComp t))
    (hcusp : graphComp cusp = cusp) (hstaircase : dualComp staircase = staircase)
    (iota : ZComp →* DComp) (FComp : MulAut DComp) (semi : DComp)
    (lineEquiv : ZComp ≃* (G ⧸ N →* ℂˣ))
    (scalar : AComp →* ZComp) (representative : AComp → DComp)
    (character : DComp → (OComp × OComp × JComp) → Irr G)
    (hfixedComp : ∀ a, FComp (representative a) = representative a)
    (hrepresentative : ∀ a,
      representative a * semi * (representative a)⁻¹ = iota (scalar a) * semi)
    (hconjugation : ∀ a, FComp (representative a) = representative a → ∀ label,
      character (representative a * semi * (representative a)⁻¹) (a • label) =
        character semi label)
    (hcentralComp : ∀ zB label g,
      character (iota zB * semi) label g =
        (lineEquiv zB (QuotientGroup.mk' N g) : ℂ) * character semi label g)
    (hclass : ∀ zB label,
      (character semi label).twist ((lineEquiv zB).comp (QuotientGroup.mk' N)) =
        character semi label → ∃ u : DComp, u * (iota zB * semi) * u⁻¹ = semi)
    (hscalarNormalForm : ∀ zB : ZComp,
      (∃ u : DComp, u * (iota zB * semi) * u⁻¹ = semi) → ∃ a : AComp, scalar a = zB)
    (hscalarInjective : Function.Injective scalar)
    (hcharacter : character semi (cusp, cusp, staircase) = rho)
    (epsilon : (OddDOriginalDiagonalQuotientR57.diagonalKernel j)) (hepsilon : epsilon ≠ 1)
    (hboundarySep : ∀ c : F.eqLocus (MonoidHom.id C),
      ∀ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 →
      ∀ zB ∈ Z, (c : C) = volume v * zB → q (phi c) = epsilon ^ (dot delta v).val)
    (hcoordSep : ∀ c : F.eqLocus (MonoidHom.id C),
      ∃ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ zB ∈ Z, (c : C) = volume v * zB),
  ∀ (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho),
  ∃ xi : Irr N, ∃ gGiven : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove (Uin selected.val).subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal gGiven) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      ((Uin selected.val).map (MulAut.conjNormal gGiven).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal gGiven).subgroupMap (Uin selected.val)).symm thetaN)) ∧
    Representation.IsIrreducible (representation chi.realization.representation
      ((Uin selected.val).map (MulAut.conjNormal gGiven).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal gGiven).subgroupMap (Uin selected.val)).symm thetaN)) ∧
    ∀ q : LiteralPair N (Uin selected.val) thetaN,
      (0 < Module.finrank ℂ (space chi.realization.representation
        (literalUpper N (Uin selected.val) thetaN q) (literalTheta N (Uin selected.val) thetaN q)) ↔
        ∃ n : N, (n : G) • (QuotientGroup.mk gGiven : LiteralPair N (Uin selected.val) thetaN) = q) := by
  case_b_closure_exact (by
    intro selected Uin thetaN Wc
    intro C H T instC instH instT F phi action hconj j FH FT hf model hN Ubar hUbase
      iC hmodelC S Fq K instS instDecS instFq instFiniteFq instK instAlg instAlgebraic
      lengths coeff hcoeff hodd Pbar piK piF rootCount x y scale hroot hj
      p instPrime instChar instPrimeAlg psi htwo Xmatrix hcentral hformula
      Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B0 instNormalB instFiniteB hTorus zB lambdaB hcomm hpair hindex
      centralPoint hnegative volumePoint hbase hvolume
    intro ACliff instACliff hphi zH ESep volumeH hcentre hvolumeH cliff minusOne blockIndex generator
    intro hClifford hE hB0 hiC hcovC hTorusRange w hBN RP UP BP TH
    intro JP EU EB HU HJ HTH XA omegaReg hzReg hzzReg hwReg hwzReg
    intro hwordsReg hHzReg hHwReg hTzReg hTwReg hLangHReg hLangTReg CCount rawInstance1 sCount FCount ZCount
    intro hZCount KCount z0Count volumeCount deltaCount hdeltaEvenCount hFCount hcommCount i hi q hqReg
    intro hcoord obstruction hboundary hbaseCountOriginal hvolumeCountOriginal Tnormal hTReg AComp OComp JComp ZComp DComp
    intro rawInstance2 rawInstance3 rawInstance4 rawInstance5 kComp gComp graphComp dualComp oddComp cusp staircase hcoordinates
    intro hkComp hgComp hcusp hstaircase iota FComp semi lineEquiv scalar representative character hfixedComp
    intro hrepresentative hconjugation hcentralComp hclass hscalarNormalForm hscalarInjective hcharacter epsilon hepsilon hboundarySep hcoordSep chi
    intro hchi
    classical
    have hrefined := actual_refined_regular_embedding_case_B
        (N := N) (rho := rho) (U0 := Uin selected.val)
        (theta0 := thetaN) (F := F) (phi := phi)
        (hphi := hphi) (act := action) (hconj := hconj)
        (Z := Z) (hZ := hZ) (z0 := z0)
        (hz0 := hz0) (hz02 := hz02) (volume := volume)
        (delta := delta) (hdeltaEven := hdeltaEven) (hdelta := hdelta)
        (hF := hF) (hcommVolume := hcommVolume) (hLang := hLang)
        (B0 := B0) (z := zB) (lambda := lambdaB)
        (hcomm := hcomm) (hpair := hpair) (hindex := hindex)
        (c0 := centralPoint) (hnegative := hnegative) (h := volumePoint)
        (hbase := hbase) (hvolume := hvolume) (w := w)
        (hBN := hBN) (HReg := H) (TReg := T)
        (jReg := j) (FHReg := FH) (FTReg := FT)
        (zReg := zH) (omegaReg := omegaReg) (hzReg := hzReg)
        (hzzReg := hzzReg) (hwReg := hwReg) (hwzReg := hwzReg)
        (hwordsReg := hwordsReg) (hHzReg := hHzReg) (hHwReg := hHwReg)
        (hTzReg := hTzReg) (hTwReg := hTwReg) (hLangHReg := hLangHReg)
        (hLangTReg := hLangTReg) (modelReg := model) (hNReg := hN)
        (iCReg := iC) (hiCReg := hiC) (hmodelCReg := hmodelC)
        (hcovCReg := hcovC) (hTorusRangeReg := hTorusRange) (CCount := CCount)
        (sCount := sCount) (FCount := FCount) (ZCount := ZCount)
        (hZCount := hZCount) (KCount := KCount) (z0Count := z0Count)
        (volumeCount := volumeCount) (deltaCount := deltaCount) (hdeltaEvenCount := hdeltaEvenCount)
        (hFCount := hFCount) (hcommCount := hcommCount) (i := i)
        (hi := hi) (q := q) (hqReg := hqReg)
        (hcoord := hcoord) (obstruction := obstruction) (hboundary := hboundary)
        (hbaseCountOriginal := hbaseCountOriginal) (hvolumeCountOriginal := hvolumeCountOriginal) (T := Tnormal)
        (hTReg := hTReg) (AComp := AComp) (OComp := OComp)
        (JComp := JComp) (ZComp := ZComp) (DComp := DComp)
        (kComp := kComp) (gComp := gComp) (graphComp := graphComp)
        (dualComp := dualComp) (oddComp := oddComp) (cusp := cusp)
        (staircase := staircase) (hcoordinates := hcoordinates) (hkComp := hkComp)
        (hgComp := hgComp) (hcusp := hcusp) (hstaircase := hstaircase)
        (iota := iota) (FComp := FComp) (semi := semi)
        (lineEquiv := lineEquiv) (scalar := scalar) (representative := representative)
        (character := character) (hfixedComp := hfixedComp) (hrepresentative := hrepresentative)
        (hconjugation := hconjugation) (hcentralComp := hcentralComp) (hclass := hclass)
        (hscalarNormalForm := hscalarNormalForm) (hscalarInjective := hscalarInjective) (hcharacter := hcharacter)
        (ESep := ESep) (hE := hE) (hB0 := hB0)
        (epsilon := epsilon) (hepsilon := hepsilon) (hboundarySep := hboundarySep)
        (hcoordSep := hcoordSep)
    let packet : OddDOriginalLiteralIncidenceR55.Packet N rho :=
      OrdinaryCharacterAction.selectedElement _ chi hchi
    have hliteral := original_refined_result_to_literal N (Uin selected.val) thetaN phi action
      w.label hconj B0 chi (hrefined packet)
    have htransport :=
      OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport
        (rho := rho) (O := O) (r := r) (hr := hr)
        (s := s) (Ac := Ac) (pc := pc) (Fc := Fc)
        (hc := hc) (c0 := c0) (Drho := Drho) (Gamma := Gamma)
        (Y := Y) (hTaylor := hTaylor) (hY := hY) (U := U)
        (theta := theta) (ell := ell) (hTheta := hTheta) (opp := opp)
        (hGGGR := hGGGR) (hs := hs) (hCusp := hCusp) (hHook := hHook)
        (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH)
        (hJordan := hJordan) (N := N) (hUN := hUN) (chi := chi)
        (hchi := hchi)
    let xi := htransport.choose
    let gGiven := htransport.choose_spec.choose
    have hTransportData := htransport.choose_spec.choose_spec
    have hxi := hTransportData.1
    have hthetaXi := hTransportData.2.1
    have hGiven := hTransportData.2.2.1
    have hpos := hTransportData.2.2.2.1
    exact original_given_literal_consequence N rho (Uin selected.val) thetaN chi
      hliteral xi gGiven hxi hthetaXi hGiven hpos
  )
end OriginalSelectedGivenCaller

run_cmd do
  let environment ← Lean.getEnv
  match environment.find? `Feit.OddDOriginalY1SelectedCaseBProjectorR67.original_y1_same_selected_case_b_given_projector with
  | none =>
    Lean.logInfo "CASE_B_POST_DECL present=false kind=unavailable valuePresent=false typeFlags=unavailable valueFlags=unavailable closureCertified=false"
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
    Lean.logInfo s!"CASE_B_POST_DECL present=true kind={kind} valuePresent={value.isSome} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} {valueFlags} closureCertified=false"

end Feit.OddDOriginalY1SelectedCaseBProjectorR67
