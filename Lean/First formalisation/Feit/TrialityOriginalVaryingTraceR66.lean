import Mathlib.Lean.Elab.Term
import Mathlib.Util.CountHeartbeats
import Feit.TrialityVaryingActionReindexR63
import Feit.TrialityOriginalRawActionComparisonR66
import Feit.TrialityVaryingRawTraceR63
import Feit.TrialityVaryingSourceTargetCertificatesR67
import Feit.TrialityOriginalVaryingStatementR67

/-! The varying trace identity on the SAME original selected geometric witness.
The raw action and raw/product Euler comparison are retained proved parents.
The two supplied forward point facts are structural coordinate identifications;
no action equality, trace equality, hRadical or character outcome is a premise.
The constant trace, common dual coordinates, Taylor membership and BDR remain
separate original joins. Parent FULL and independent native gates are mandatory. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalVaryingTraceR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityOriginalGeometricPacketR57 TrialityOriginalTerminalFModelR58
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm

-- Exact retained Name.num0 from its accepted stored inventory; no visibility change.
local macro "originalTranslationActionAtPrivate" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.TrialityVaryingActionReindexR63
    `Feit.TrialityVaryingActionReindexR63.translationActionAt)).raw⟩

section
set_option stderrAsMessages false

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_VARYING_TRACE_BEFORE_SCALAR_HELPERS"
    (← IO.getStderr).flush

/-- The SAME cohomology spaces and automorphism value give the same scalar trace. -/
private theorem eulerTraceAt_eq
    {k : Type} [Field k] {p : ℕ}
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p) (X : ClassicalCompactSupportInterfaceR8.Geometry k) (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    {A B : Type} [Group A] [Group B]
    (a : A →* Aut X.obj) (b : B →* Aut X.obj)
    (x : A) (y : B) (h : a x = b y) :
    ClassicalCompactSupportInterfaceR8.eulerTrace C X ell a x = ClassicalCompactSupportInterfaceR8.eulerTrace C X ell b y := by
  change (∑ i ∈ Finset.range (C.lastDegree X ell + 1),
    (-1 : ℂ)^i * (C.automorphismRepresentation X ell i).character (a x)) =
    (∑ i ∈ Finset.range (C.lastDegree X ell + 1),
    (-1 : ℂ)^i * (C.automorphismRepresentation X ell i).character (b y))
  exact congrArg (fun z : Aut X.obj =>
    ∑ i ∈ Finset.range (C.lastDegree X ell + 1),
      (-1 : ℂ)^i * (C.automorphismRepresentation X ell i).character z) h

/-- The SAME scalar trace function, elaborated on two automorphism values only. -/
private def scalarEulerTraceAt
    {k : Type} [Field k] {p : ℕ}
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (X : ClassicalCompactSupportInterfaceR8.Geometry k)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    (z : Aut X.obj) : ℂ :=
  ∑ i ∈ Finset.range (C.lastDegree X ell + 1),
    (-1 : ℂ)^i * (C.automorphismRepresentation X ell i).character z

private theorem scalarEulerTraceAt_eq
    {k : Type} [Field k] {p : ℕ}
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (X : ClassicalCompactSupportInterfaceR8.Geometry k)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    {x y : Aut X.obj} (h : x = y) :
    scalarEulerTraceAt C X ell x = scalarEulerTraceAt C X ell y :=
  congrArg (scalarEulerTraceAt C X ell) h

/-- Expand one SAME action endpoint into its scalar trace in a small context. -/
private theorem eulerTrace_eq_scalarEulerTraceAt
    {k : Type} [Field k] {p : ℕ}
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (X : ClassicalCompactSupportInterfaceR8.Geometry k)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    {A : Type} [Group A] (a : A →* Aut X.obj) (x : A) :
    ClassicalCompactSupportInterfaceR8.eulerTrace C X ell a x =
      scalarEulerTraceAt C X ell (a x) := rfl

/-- Compose the SAME raw comparison and scalar transport in a small context. -/
private theorem eulerTrace_of_raw_and_scalar
    {k : Type} [Field k] {p : ℕ}
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (X : ClassicalCompactSupportInterfaceR8.Geometry k)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    {A B : Type} [Group A] [Group B]
    {a : A →* Aut X.obj} (b : B →* Aut X.obj)
    {f : A → ℂ} (x : A) (y : B)
    (hTrace : ClassicalCompactSupportInterfaceR8.eulerTrace C X ell a = f)
    (hScalar : scalarEulerTraceAt C X ell (a x) = scalarEulerTraceAt C X ell (b y)) :
    f x = ClassicalCompactSupportInterfaceR8.eulerTrace C X ell b y := by
  exact Eq.trans ((congrFun hTrace x).symm)
    (Eq.trans (eulerTrace_eq_scalarEulerTraceAt C X ell a x)
      (Eq.trans hScalar (eulerTrace_eq_scalarEulerTraceAt C X ell b y).symm))

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_VARYING_TRACE_AFTER_SCALAR_HELPERS"
    (← IO.getStderr).flush

-- Assemble only the retained theorem application. Every argument is the
-- original local value or exactly the corresponding V7 structural expression.
-- No custom assignment, skipped checking, source theorem or added hypothesis.
elab "trialityVaryingCheckedActionR67 " k0:ident B0:ident sk0:ident
    eN0:ident eL0:ident n0:ident l0:ident hU0:ident hL0:ident
    " against " target0:term : tactic => do
  unless (← Lean.Elab.Tactic.getGoals).length == 1 do
    Lean.throwError "Triality checked action needs one goal"
  Lean.Elab.Tactic.withMainContext do
    let env ← Lean.getEnv
    let opts ← Lean.getOptions
    unless env.header.trustLevel == 0 do
      Lean.throwError "Triality checked action requires trust zero"
    if Lean.debug.skipKernelTC.get opts || Lean.Elab.async.get opts then
      Lean.throwError "Triality checked action requires synchronous kernel checking"
    unless #[k0.getId, B0.getId, sk0.getId, eN0.getId, eL0.getId,
        n0.getId, l0.getId, hU0.getId, hL0.getId] ==
        #[`k, `B1, `skew, `eN1, `eL1, `n, `l, `hUpper1trace, `hLower1] do
      Lean.throwError "Triality checked action requires exact original coordinates"
    let parent := Lean.mkPrivateNameCore `Feit.TrialityVaryingActionReindexR63
      `Feit.TrialityVaryingActionReindexR63.translationActionAt
    let .thmInfo info ← Lean.getConstInfo parent
      | Lean.throwError "Triality checked action parent is not the retained theorem"
    unless info.levelParams.isEmpty do
      Lean.throwError "Triality checked action unexpected universes"
    let mut spine := info.type
    let mut binderCount := 0
    while spine.isForall do
      binderCount := binderCount + 1
      spine := spine.bindingBody!
    unless binderCount == 45 do
      Lean.throwError "Triality checked action unexpected parent arity"
    let lctx ← Lean.getLCtx
    let localArg (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let some d := lctx.findFromUserName? name
        | Lean.throwError "Triality checked action missing original local {name}"
      return Lean.mkFVar d.fvarId
    let scalarMarker (label : String) : Lean.Elab.Tactic.TacticM Unit := do
      liftM (m := IO) do
        IO.eprintln s!"FEIT_VARYING_CHECKED_ACTION_{label}"
        (← IO.getStderr).flush
    let heartbeatMarker (label : String) : Lean.Elab.Tactic.TacticM Unit := do
      let remaining ← Lean.getRemainingHeartbeats
      scalarMarker s!"HB_RAW_{label}_{remaining}"
    let smallArg (stx : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let e ← Lean.Elab.Tactic.withoutRecover <|
        Lean.Elab.Tactic.elabTerm stx none
      let e ← Lean.instantiateMVars e
      if e.hasMVar || e.hasSorry || e.hasSyntheticSorry then
        Lean.throwError "Triality checked action unresolved structural argument"
      return e
    scalarMarker "00_ENTER"
    heartbeatMarker "ENTRY"
    let argk ← localArg `k
    scalarMarker "G01_argk_DONE"
    let fieldk ← smallArg (← `(term| (inferInstance : Field $k0)))
    scalarMarker "G02_fieldk_DONE"
    let G ← smallArg (← `(term| ($B0).G))
    scalarMarker "G03_G_DONE"
    let U ← smallArg (← `(term| ($B0).U))
    scalarMarker "G04_U_DONE"
    let V ← smallArg (← `(term| ($B0).J))
    scalarMarker "G05_V_DONE"
    let i ← smallArg (← `(term| ($B0).iU ≫ ($B0).iP))
    scalarMarker "G06_i_DONE"
    let j ← smallArg (← `(term| ($B0).j))
    scalarMarker "G07_j_DONE"
    let Q ← localArg `Q1m
    scalarMarker "G08_Q_DONE"
    let R ← smallArg (← `(term| ($sk0).RG))
    scalarMarker "G09_R_DONE"
    let W ← localArg `W1m
    scalarMarker "G10_W_DONE"
    let q0 := Lean.mkIdent `Q1m
    scalarMarker "G11_q0_DONE"
    let w0 := Lean.mkIdent `W1m
    scalarMarker "G12_w0_DONE"
    let cert0 := Lean.mkIdent `cert
    scalarMarker "G13_cert0_DONE"
    heartbeatMarker "AFTER_G13"
    let geometryArgs := #[argk, fieldk, G, U, V, i, j, Q, R, W]
    let checkedGeometry (name : Lean.Name) (isTheorem : Bool) :
        Lean.Elab.Tactic.TacticM Lean.Expr := do
      let info ← Lean.getConstInfo name
      match info with
      | .defnInfo _ =>
        if isTheorem then Lean.throwError "Triality geometry expected retained theorem"
      | .thmInfo _ =>
        unless isTheorem do Lean.throwError "Triality geometry expected retained definition"
      | _ => Lean.throwError "Triality geometry constant has unexpected declaration kind"
      unless info.levelParams.isEmpty do
        Lean.throwError "Triality geometry constant has unexpected universes"
      let mut telescope := info.type
      let mut arity := 0
      while telescope.isForall do
        arity := arity + 1
        telescope := telescope.bindingBody!
      unless arity == 10 && geometryArgs.size == 10 do
        Lean.throwError "Triality geometry constant has unexpected exact arity"
      let application := Lean.mkAppN (Lean.mkConst name []) geometryArgs
      if application.hasMVar || application.hasSorry || application.hasSyntheticSorry then
        Lean.throwError "Triality geometry application contains unresolved or placeholder expression"
      scalarMarker (if isTheorem then "ORBIT_SQUARE_BEFORE_CHECK" else "ORBIT_BEFORE_CHECK")
      unless isTheorem do heartbeatMarker "ORBIT_BEFORE_CHECK"
      Lean.Meta.check application
      scalarMarker (if isTheorem then "ORBIT_SQUARE_AFTER_CHECK" else "ORBIT_AFTER_CHECK")
      unless isTheorem do heartbeatMarker "ORBIT_AFTER_CHECK"
      scalarMarker (if isTheorem then "ORBIT_SQUARE_BEFORE_INFER" else "ORBIT_BEFORE_INFER")
      let applicationType ← Lean.Meta.inferType application
      scalarMarker (if isTheorem then "ORBIT_SQUARE_AFTER_INFER" else "ORBIT_AFTER_INFER")
      if applicationType.hasMVar || applicationType.hasSorry || applicationType.hasSyntheticSorry then
        Lean.throwError "Triality geometry application type contains unresolved or placeholder expression"
      return application
    let orbit ← checkedGeometry ``HomogeneousQuotientIntersectionMapR8.orbit false
    scalarMarker "G14_orbit_DONE"
    let ho ← checkedGeometry ``HomogeneousQuotientIntersectionMapR8.orbit_square true
    scalarMarker "G15_ho_DONE"
    let F ← smallArg (← `(term| ($B0).sigma))
    scalarMarker "G16_F_DONE"
    let u ← smallArg (← `(term| ($B0).step))
    scalarMarker "G17_u_DONE"
    let hu ← smallArg (← `(term| ($B0).imageFactorization.symm))
    scalarMarker "G18_hu_DONE"
    scalarMarker "10_GEOMETRY"
    let n ← localArg `n
    let m ← localArg `l
    let n' ← smallArg (← `(term| $eN0 $n0))
    let m' ← smallArg (← `(term| $eL0 $l0))
    let N ← Lean.Meta.inferType n
    let M ← Lean.Meta.inferType m
    let N' ← Lean.Meta.inferType n'
    let M' ← Lean.Meta.inferType m'
    let group (carrier : Lean.Expr) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let e ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``Group #[carrier])
      let e ← Lean.instantiateMVars e
      if e.hasMVar || e.hasSorry || e.hasSyntheticSorry then
        Lean.throwError "Triality checked action unresolved original group instance"
      return e
    let gN ← group N
    let gM ← group M
    let gN' ← group N'
    let gM' ← group M'
    scalarMarker "20_CARRIERS"
    let a ← localArg `a1raw
    let b ← localArg `b1raw
    let s ← localArg `s1raw
    let t ← localArg `t1raw
    let hs ← smallArg (← `(term| ($cert0).2.2.2))
    let ht ← localArg `ht1raw
    let haF ← smallArg (← `(term| ($cert0).2.1))
    let hbF ← smallArg (← `(term| ($cert0).2.2.1))
    let a' ← smallArg (← `(term| GroupSchemeFixedPointActionR8.inclusion $k0 ($B0).sigma))
    let b' ← smallArg (← `(term| EvenDOriginalBDRNormalTraceR57.lowerPoint $B0))
    let s' ← localArg `cUModel
    let t' ← localArg `cJModel
    let hs' ← localArg `hcUModel
    let ht' ← localArg `hcJModel
    let haF' ← smallArg (← `(term| GroupSchemeFixedPointActionR8.inclusion_fixed $k0 ($B0).sigma))
    let hbF' ← smallArg (← `(term| EvenDOriginalBDRNormalTraceR57.lowerPoint_fixed $B0))
    let hA ← smallArg (← `(term| ($hU0 $n0).symm))
    let hB ← smallArg (← `(term| ($hL0 $l0).symm))
    scalarMarker "30_ARGUMENTS"
    let args := #[argk,fieldk,G,U,V,i,j,Q,R,W,orbit,ho,F,u,hu,
      N,M,N',M',gN,gM,gN',gM',a,b,s,t,hs,ht,haF,hbF,
      a',b',s',t',hs',ht',haF',hbF',n,m,n',m',hA,hB]
    unless args.size == 45 do
      Lean.throwError "Triality checked action argument count mismatch"
    let application := Lean.mkAppN (Lean.mkConst parent []) args
    if application.hasMVar || application.hasSorry || application.hasSyntheticSorry then
      Lean.throwError "Triality checked action contains unresolved or placeholder expression"
    Lean.Meta.check application
    scalarMarker "40_CHECKED"
    let applicationType ← Lean.Meta.inferType application
    scalarMarker "42_APPLICATION_TYPE_INFERRED"
    let explicitTarget ← smallArg target0
    scalarMarker "45_SCALAR_TARGET_ELABORATED"
    unless (← Lean.Meta.isDefEq applicationType explicitTarget) do
      Lean.throwError "Triality checked action has different explicit original scalar target"
    scalarMarker "47_SCALAR_TARGET_MATCHED"
    let target ← (← Lean.Elab.Tactic.getMainGoal).getType
    unless (← Lean.Meta.isDefEq applicationType target) do
      Lean.throwError "Triality checked action has different actual target"
    scalarMarker "50_TARGET"
    Lean.Elab.Tactic.closeMainGoal `trialityVaryingCheckedActionR67 application

-- Extract the original proposition, never the reflexivity certificate as its proof.
syntax (name := trialityOriginalCachedTypeR67) "trialityOriginalCachedTypeR67 " term:max : term

@[term_elab «trialityOriginalCachedTypeR67»]
def elabTrialityOriginalCachedTypeR67 : Lean.Elab.Term.TermElab := fun stx expectedType? => do
  let env ← Lean.getEnv
  let opts ← Lean.getOptions
  unless env.header.trustLevel == 0 do
    Lean.throwError "Triality cached TYPE requires trust zero"
  if Lean.debug.skipKernelTC.get opts || Lean.Elab.async.get opts then
    Lean.throwError "Triality cached TYPE requires ordinary synchronous kernel checking"
  let cleanOpen (label : String) (e : Lean.Expr) : Lean.Elab.Term.TermElabM Unit := do
    if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasLooseBVars then
      Lean.throwError "Triality cached TYPE contains a placeholder or loose variable: {label}"
    let lctx ← Lean.getLCtx
    if (e.find? fun sub => match sub with
        | .fvar id => !lctx.contains id
        | _ => false).isSome then
      Lean.throwError "Triality cached TYPE contains a foreign free variable: {label}"
  let application ← Lean.Elab.Term.withoutErrToSorry <|
    Lean.Elab.Term.elabTerm stx[1] none (catchExPostpone := false)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let application ← Lean.instantiateMVars application
  cleanOpen "certificate application" application
  let parent := `Feit.TrialityOriginalVaryingStatementR67.statement_representation_reflexive
  let .const actualName levels := application.getAppFn
    | Lean.throwError "Triality cached TYPE needs the exact certificate application"
  unless actualName == parent && levels.isEmpty do
    Lean.throwError "Triality cached TYPE changed certificate or universes"
  let constant ← Lean.getConstInfo parent
  let .thmInfo info := constant
    | Lean.throwError "Triality cached TYPE parent is not the accepted theorem"
  unless !constant.isUnsafe && !constant.isPartial && info.levelParams.isEmpty do
    Lean.throwError "Triality cached TYPE parent kind or universes differ"
  if info.type.hasSorry || info.type.hasSyntheticSorry || info.type.hasMVar ||
      info.type.hasFVar || info.type.hasLooseBVars || info.value.hasSorry ||
      info.value.hasSyntheticSorry || info.value.hasMVar || info.value.hasFVar ||
      info.value.hasLooseBVars then
    Lean.throwError "Triality cached TYPE parent is not a closed checked certificate"
  unless info.type.getNumHeadForalls == 22 && info.value.getNumHeadLambdas == 22 do
    Lean.throwError "Triality cached TYPE parent initial telescope differs"
  let args := application.getAppArgs
  unless args.size == 22 do
    Lean.throwError "Triality cached TYPE requires all22 original arguments"
  let lctx ← Lean.getLCtx
  let localIds := lctx.getFVarIds
  unless localIds.size >= 22 do
    Lean.throwError "Triality cached TYPE original parameter context has fewer than 22 entries"
  let initialIds := localIds.extract (localIds.size - 22) localIds.size
  let originalNames : Array (Option Lean.Name) :=
    #[some `K, some `k, none, none, none, none, none,
      some `D0, some `F, some `hQuotient, some `hProduct, some `E0,
      some `sigma, some `tauL, some `iLevi, some `hFL, some `y0,
      some `m, some `hroot, some `hDomainG, none, none]
  let mut certificateType := info.type
  for i in [:22] do
    let localDecl ← Lean.Meta.getFVarLocalDecl (Lean.mkFVar initialIds[i]!)
    unless args[i]! == Lean.mkFVar initialIds[i]! &&
        !(localDecl.isLet (allowNondep := true)) do
      Lean.throwError "Triality cached TYPE changed original parameter slot {i}"
    if let some name := originalNames[i]! then
      unless localDecl.userName == name do
        Lean.throwError "Triality cached TYPE changed original parameter name at slot {i}"
    let .forallE _ domain body binderInfo := certificateType
      | Lean.throwError "Triality cached TYPE initial binder is not a literal forall"
    unless localDecl.binderInfo == binderInfo do
      Lean.throwError "Triality cached TYPE changed binder information at slot {i}"
    unless (← Lean.Meta.isDefEq (← Lean.Meta.inferType args[i]!) domain) do
      Lean.throwError "Triality cached TYPE changed parameter domain at slot {i}"
    certificateType := body.instantiate1 args[i]!
  let .letE storageName propSort originalProposition certificateBody nondep := certificateType
    | Lean.throwError "Triality cached TYPE has no literal original-proposition storage let"
  unless storageName == `originalStatement && propSort.isProp && !nondep do
    Lean.throwError "Triality cached TYPE storage identity differs"
  unless certificateBody.isAppOfArity ``Eq 3 do
    Lean.throwError "Triality cached TYPE storage conclusion is not literal equality"
  let equalityArgs := certificateBody.getAppArgs
  unless equalityArgs[0]!.isProp && equalityArgs[1]! == Lean.mkBVar 0 &&
      equalityArgs[2]! == Lean.mkBVar 0 do
    Lean.throwError "Triality cached TYPE certificate must equate its bound proposition with itself"
  cleanOpen "extracted original proposition" originalProposition
  let inferredCertificateType ← Lean.Meta.inferType application
  unless (← Lean.Meta.isDefEq certificateType inferredCertificateType) do
    Lean.throwError "Triality cached TYPE reconstructed certificate type differs"
  Lean.Meta.check originalProposition
  let propositionType ← Lean.Meta.inferType originalProposition
  unless (← Lean.Meta.isDefEq propositionType (Lean.mkSort .zero)) do
    Lean.throwError "Triality cached TYPE extracted value is not a proposition"
  if let some expectedType := expectedType? then
    unless (← Lean.Meta.isDefEq propositionType expectedType) do
      Lean.throwError "Triality cached TYPE has a different expected type"
    cleanOpen "post-conversion expected type" (← Lean.instantiateMVars expectedType)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  for (label, expr) in #[("application", application),
      ("certificate TYPE", certificateType), ("inferred certificate TYPE", inferredCertificateType),
      ("original proposition", originalProposition), ("original proposition TYPE", propositionType)] do
    cleanOpen ("post-constraint " ++ label) (← Lean.instantiateMVars expr)
  let result ← Lean.instantiateMVars originalProposition
  let resultType ← Lean.instantiateMVars (← Lean.Meta.inferType result)
  cleanOpen "returned original proposition" result
  cleanOpen "returned inferred TYPE" resultType
  unless (← Lean.Meta.isDefEq resultType (Lean.mkSort .zero)) do
    Lean.throwError "Triality cached TYPE returned value lost its proposition type"
  cleanOpen "final returned proposition" (← Lean.instantiateMVars result)
  cleanOpen "final returned inferred TYPE" (← Lean.instantiateMVars resultType)
  return ← Lean.instantiateMVars result


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_VARYING_TRACE_BEFORE_PUBLIC_COMMAND"
    (← IO.getStderr).flush

/-- Original varying Euler trace at the actual upper and lower raw coordinates. -/
theorem original_varying_trace
    (K k : Type) [instFieldK : Field K] [instFintypeK : Fintype K]
    [instFieldk : Field k] [instAlgebraKk : Algebra K k] [instAlgClosedk : IsAlgClosed k]
    (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient)
    (sigma : End D0.G) (tauL : End E0.M) (iLevi : E0.M ⟶ D0.G)
    (hFL : E0.sigmaM ≫ iLevi = iLevi ≫ F)
    (y0 : fixedPoints k F) (m : ℕ) (hroot : sigma ^ m = F)
    (hDomainG : FiniteModelSteinbergR11.Domain K k D0.G sigma)
    [instFintypeFG : Fintype (fixedPoints k F)]
    [instFiniteFL : Finite (fixedPoints k E0.sigmaM)] :
    trialityOriginalCachedTypeR67
      (@Feit.TrialityOriginalVaryingStatementR67.statement_representation_reflexive
        K k instFieldK instFintypeK instFieldk instAlgebraKk instAlgClosedk
        D0 F hQuotient hProduct E0 sigma tauL iLevi hFL y0 m hroot hDomainG
        instFintypeFG instFiniteFL) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_TRACE_ENTRY"
      (← IO.getStderr).flush
  run_tac do
    let remaining ← Lean.getRemainingHeartbeats
    liftM (m := IO) do
      IO.eprintln s!"FEIT_VARYING_TRACE_HB_RAW_PUBLIC_ENTRY_{remaining}"
      (← IO.getStderr).flush
  intro a0 H theta d p instCharP hp C hSupport hIso ell E psiD Dd Ed psiL
    hpower hrestrict hpowerL Avary hProdReductive
    hVaryParabolic hProdLevi hVaryComplete hVaryRadical hProdPositive
    cU hcU eNOriginal eLOriginal I skew B1 eN1 eL1 a1raw b1raw hUpper1trace hLower1
    Q1m W1m iRaw1trace hFactor1trace hSquare1trace hReg1 Y1
    s1raw t1component t1raw cUModel cJModel certPair cert ht1raw hcUModel hcJModel rho1 n l
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_TRACE_AFTER_INTRO"
      (← IO.getStderr).flush
  run_tac do
    let remaining ← Lean.getRemainingHeartbeats
    liftM (m := IO) do
      IO.eprintln s!"FEIT_VARYING_TRACE_HB_RAW_PUBLIC_AFTER_INTRO_{remaining}"
      (← IO.getStderr).flush
  have hAction := by
    trialityVaryingCheckedActionR67 k B1 skew eN1 eL1 n l hUpper1trace hLower1 against (
      (TrialityVaryingRawActionR63.rawAction K k Dd (m - 1) F hpower
        hQuotient hProduct Ed cU hcU
        eNOriginal
        eLOriginal
        iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
        hProdLevi hVaryComplete hVaryRadical hProdPositive) (n,l) =
      rho1 (eN1 n,eL1 l)
    )
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_TRACE_AFTER_ACTION"
      (← IO.getStderr).flush
  have hTrace := TrialityVaryingRawTraceR63.euler_trace K k Dd (m - 1) F hpower
    hQuotient hProduct Ed cU hcU
    eNOriginal
    eLOriginal
    iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
    hProdLevi hVaryComplete hVaryRadical hProdPositive hp C hSupport hIso ell
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_TRACE_AFTER_RAW_TRACE"
      (← IO.getStderr).flush
  have hFinalTrace := scalarEulerTraceAt_eq C Y1 ell hAction
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_TRACE_AFTER_FINAL_TRANSPORT"
      (← IO.getStderr).flush
  have hComposedTrace := eulerTrace_of_raw_and_scalar C Y1 ell rho1
    (a := TrialityVaryingRawActionR63.rawAction K k Dd (m - 1) F hpower
        hQuotient hProduct Ed cU hcU
        eNOriginal
        eLOriginal
        iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
        hProdLevi hVaryComplete hVaryRadical hProdPositive)
    (f := ClassicalCompactSupportInterfaceR8.eulerTrace C
      (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
      (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction)
    (n,l) (eN1 n,eL1 l) hTrace hFinalTrace
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_TRACE_AFTER_COMPOSED_TRACE"
      (← IO.getStderr).flush
  exact hComposedTrace
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_TRACE_AFTER_FINAL_TRACE"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_VARYING_TRACE_AFTER_PUBLIC_COMMAND"
    (← IO.getStderr).flush

end

end Feit.TrialityOriginalVaryingTraceR66
