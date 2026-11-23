import Lean
import Lean.Util.PtrSet
import Feit.Resume36NoGraphOriginalProofCacheR36
import Feit.SourceNoGraphConstantActionR36
import Feit.SourceNoGraphComparisonCoverR36
import Feit.SelectedGraphLowerInvariantR36
import Feit.ProperLeviProjectionInputR35
import Feit.SourceLinearOrbitRegularSelectionR8
import Feit.SourceUnitaryOrbitRegularSelectionR8
import Feit.SourceOriginalLeviGeometryR8
import Feit.VaryingSkewLangReductionR8

/-! WORK ONLY: original compatibility diagnostic. Eight kernel theorems are
the four reviewed phases for each sign, not eight new manuscript conclusions.
No accepted ancestor values, types or bodies are audited again here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped Classical

/- WORK ONLY: diagnostic context machinery, not an executed application check.
   Insert only in the independently reviewed compatibility diagnostic after
   the actual ConstantAction parent is available. No source telescope is copied. -/
open Lean Meta Elab Term

namespace NoGraphOriginalInheritedContextR36

abbrev Bindings := Array (Name × Expr)

inductive ExtractSpec where
  | value (name : Name)
  | witness (name : Name) (rest : ExtractSpec)
  | pair (left right : ExtractSpec)

private def closeLet (x : Expr) (values : Array Expr) : MetaM (Array Expr) :=
  values.mapM fun value =>
    mkLetFVars #[x] value (usedLetOnly := false) (generalizeNondepLet := false)

/-- Every local field is the value/projection of the single supplied proof.
No field is introduced as a fresh mathematical hypothesis. -/
private partial def unpack (spec : ExtractSpec) (proof : Expr) (bindings : Bindings)
    (next : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  let type ← whnf (← inferType proof)
  match spec with
  | .value name =>
    unless ← isProp type do
      throwError "Expected proof field {name}, got {type}"
    withLetDecl name type proof fun value => do
      closeLet value (← next (bindings.push (name, value)))
  | .witness name rest =>
    unless type.isAppOfArity ``Exists 2 do
      throwError "Expected existential witness {name}, got {type}"
    let value ← mkAppM ``Classical.choose #[proof]
    let evidence ← mkAppM ``Classical.choose_spec #[proof]
    withLetDecl name (← inferType value) value fun chosen => do
      let selectedBody := mkApp type.getAppArgs[1]! chosen
      withLetDecl (name.appendAfter "_selected_spec") selectedBody evidence fun sameEvidence => do
        let results ← unpack rest sameEvidence (bindings.push (name, chosen)) next
        closeLet chosen (← closeLet sameEvidence results)
  | .pair left right =>
    unless type.isAppOfArity ``And 2 do
      throwError "Expected native conjunction, got {type}"
    let p ← mkAppM ``And.left #[proof]
    let q ← mkAppM ``And.right #[proof]
    unpack left p bindings fun current => unpack right q current next

/-- Exact return-tree names from the reviewed Fiber367 public theorem.
The action names hK/ha respectively mean H covariance / corrected-word covariance.
The separate hPowerElementOne, hFixed and hConj remain retained for the ordinary
projection model. They are not replaced by new comparison assumptions. -/
private def fiberSpec : ExtractSpec :=
  let tail := ([`hs, `hpsi, `hF, `hpower, `hK, `ha, `hi, `hzero, `hFixed] : List Name).foldr
    (fun name rest => .pair (.value name) rest) (.value `hConj)
  let tail := ExtractSpec.witness `A (.witness `V tail)
  let tail := ([`hx, `ho, `hgen, `hPowerElementOne] : List Name).foldr
    (fun name rest => .pair (.value name) rest) tail
  ([`l, `h, `hN, `hNH, `hC, `hCH, `x] : List Name).foldr ExtractSpec.witness tail

/-- Inherit the genuine forall telescope and apply that theorem once.
Any further continuation must reuse the let-bound selected witness tree. -/
def withFiber (theoremName : Name)
    (next : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  let info ← getConstInfo theoremName
  let constant := Lean.mkConst theoremName (info.levelParams.map Level.param)
  forallTelescope info.type fun xs _ => do
    let bindings ← xs.mapM fun x => do
      return ((← x.fvarId!.getDecl).userName, x)
    let selected := mkAppN constant xs
    let values ← unpack fiberSpec selected bindings next
    values.mapM fun value => mkLambdaFVars xs value

/-- Apply a compiled declaration under the inherited context. Shared names must
have definitionally equal types. Fresh binders must occur in the caller's exact
reviewed structural/published-input allowlist; native conclusion fields are never
silently introduced. The returned application and context remain in scope only
inside the continuation. -/
partial def withAppliedDeclaration (declaration : Name) (bindings : Bindings)
    (allowedFresh : Array Name) (renames : Array (Name × Name))
    (stopBefore : Array Name)
    (next : Bindings → Expr → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  let info ← getConstInfo declaration
  let constant := Lean.mkConst declaration (info.levelParams.map Level.param)
  let rec loop (type term : Expr) (current : Bindings) : TermElabM (Array Expr) := do
    match type with
    | .forallE name domain body binderInfo =>
      if stopBefore.contains name then
        return ← next current term
      let selectedName := (renames.find? (fun row => row.1 == name)).map Prod.snd |>.getD name
      let named := current.find? (fun row => row.1 == selectedName)
      if binderInfo.isInstImplicit then
        let usable ← match named with
          | some (_, value) => do
            if ← isDefEq (← inferType value) domain then pure (some value) else pure none
          | none => pure none
        let instance? ← match usable with
          | some value => pure (some value)
          | none => observing? (synthInstance domain)
        if let some value := instance? then
          loop (body.instantiate1 value) (mkApp term value) current
        else if allowedFresh.contains selectedName then
          withLocalDecl selectedName binderInfo domain fun value => do
            let results ← loop (body.instantiate1 value) (mkApp term value)
              (current.push (selectedName, value))
            results.mapM fun result => mkLambdaFVars #[value] result
        else
          throwError "Missing original instance {name} at {declaration}: {domain}"
      else if let some (_, value) := named then
        unless ← isDefEq (← inferType value) domain do
          throwError "Shared original binder {name} has incompatible type at {declaration}"
        loop (body.instantiate1 value) (mkApp term value) current
      else if allowedFresh.contains selectedName then
        withLocalDecl selectedName binderInfo domain fun value => do
          let results ← loop (body.instantiate1 value) (mkApp term value)
            (current.push (selectedName, value))
          results.mapM fun result => mkLambdaFVars #[value] result
      else
        throwError "Unapproved new original premise {name} at {declaration}: {domain}"
    | .letE name domain value body _ =>
      withLetDecl name domain value fun localValue => do
        closeLet localValue (← loop (body.instantiate1 localValue) term
          (current.push (name, localValue)))
    | _ => next current term
  loop info.type constant bindings

private def selectionSpec : ExtractSpec :=
  .witness `beta (([`hseries, `hSelectedSigned, `hfields, `hunique,
    `hnormalizer, `hwhole, `hBetaStabilizer] : List Name).foldr
      (fun name rest => .pair (.value name) rest) (.value `hUpperCover))

private def withNamedValue (name : Name) (value : Expr) (bindings : Bindings)
    (next : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  withLetDecl name (← inferType value) value fun localValue => do
    closeLet localValue (← next (bindings.push (name, localValue)))

/-- Exact original selection/geometry context recipe. The final continuation
must elaborate the four small proof bodies; this function does not claim that
those pending continuations have run. No theorem name is dynamically guessed. -/
def withOriginalContext (unitary : Bool)
    (finishChecks : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  let branch := if unitary then "Unitary" else "Linear"
  let fiber := ("Feit.SourceNoGraphFiberDataR36." ++ branch ++ ".exists_same_word_fiber_data").toName
  let selection := ("Feit.Source" ++ branch ++ "OrbitRegularSelectionR8.exists_beta_whole").toName
  let actionPrefix := "Feit.SourceNoGraphConstantActionR36." ++ branch ++ "."
  let selectionRenames : Array (Name × Name) :=
    #[(`psi, `psi_DL), (`U, `U_DL), (`iK, `e),
      (`b₁, `b), (`b₂, `b), (`k₁, `k), (`k₂, `k),
      (`c₁, `c), (`c₂, `c), (`hc₁, `hc), (`hc₂, `hc)]
  let selectionInputs : Array Name :=
    #[`psi_DL, `U_DL, `hSigned, `hGalois, `hCovariance, `hPartition,
      `hConjugacy, `hEquivariance, `hNormalizer, `hLift, `chi, `hchi]
  let structuralInputs : Array Name :=
    #[`hQuotient, `Qc, `Tc, `hProduct, `hAmbient, `hOrbit, `C, `ell]
  withFiber fiber fun inherited => do
    let proceed := fun sameWord =>
      withAppliedDeclaration selection sameWord selectionInputs selectionRenames #[] fun ctx chosen =>
        unpack selectionSpec chosen ctx fun selected =>
          withAppliedDeclaration (actionPrefix ++ "original_normal_trace").toName
              selected structuralInputs #[] #[`z] fun ctx traceTerm =>
            withNamedValue `original_normal_trace_original traceTerm ctx fun ctx =>
              withAppliedDeclaration (actionPrefix ++ "diagonal_identity").toName
                  ctx #[] #[] #[`z] fun ctx diagonalTerm =>
                withNamedValue `hdiag_original diagonalTerm ctx fun ctx =>
                  withAppliedDeclaration (actionPrefix ++ "centralizer_le_stabilizer").toName
                      ctx #[] #[] #[] fun ctx centralizerTerm =>
                    withNamedValue `hC_original centralizerTerm ctx fun ctx =>
                      withAppliedDeclaration (actionPrefix ++ "lower_to_normal").toName
                          ctx #[] #[] #[`m] fun ctx lowerTerm =>
                        withNamedValue `lower_to_normal_original lowerTerm ctx finishChecks
    if unitary then
      withNamedValue `b (mkConst ``Bool.true) inherited proceed
    else
      proceed inherited

/-- Diagnostic proof addition uses the kernel, synchronously.  A Meta.check
result alone is never counted as an accepted original application. -/
def validateClosed (declaration : Name) (levelParams : List Name)
    (value : Expr) : TermElabM Unit := do
  let value ← instantiateMVars value
  if value.hasMVar || value.hasFVar || value.hasSorry then
    throwError "Unresolved or recovered term in original check {declaration}"
  check value
  let type ← instantiateMVars (← inferType value)
  if type.hasMVar || type.hasFVar || type.hasSorry then
    throwError "Unresolved or recovered type in original check {declaration}"
  unless ← isProp type do
    throwError "Original check {declaration} did not produce a proof"
  if Lean.debug.skipKernelTC.get (← getOptions) then
    throwError "Kernel checking must be enabled for original compatibility"
  withOptions (fun options => options.setBool `Elab.async false) do
    Lean.addDecl (.thmDecl { name := declaration, levelParams, type, value })
      (forceExpose := true)
  let .thmInfo actual ← getConstInfo declaration
    | throwError "Original compatibility was not stored as a theorem"
  unless actual.levelParams == levelParams && actual.type == type && actual.value == value do
    throwError "Stored original compatibility differs from the submitted proof"
  let dependencies ← Lean.collectAxioms declaration
  for dependency in dependencies do
    unless dependency == ``propext || dependency == ``Classical.choice ||
        dependency == ``Quot.sound do
      throwError "Original compatibility contains a nonstandard axiom: {dependency}"
  logInfo m!"ORIGINAL_APPLICATION_KERNEL_PASS {declaration} levels={levelParams} axioms={dependencies}"

/- WORK ONLY: append inside NoGraphOriginalInheritedContextR36 after the
   reviewed context machinery, before its end. No execution or success is
   asserted. These names abbreviate the original objects, never new premises. -/

open Feit Matrix
open Feit.FiniteTorusCharacterFourierR3 Feit.SourceScalarDualOrbitsR5
open Feit.FiniteMatrixPrimaryOrbitsR3 Feit.FiniteUnitaryEigenKernelProfilesR3
open Feit.ScalarLabelWeightedSupportR6 Feit.ScalarLabelProjectiveCentralizerR6
open Feit.ClassicalBlockRationalDLInterfaceR7 Feit.VirtualFiberProduct

private def originalAliasTerms (unitary : Bool) : Array (Name × String) :=
  let branch := if unitary then "Unitary" else "Linear"
  let frobenius := if unitary then "inverseFrobenius" else "scalarFrobenius"
  let extArgs := if unitary then "F K hquad n p" else "F n p"
  let extra := if unitary then " K hquad e" else ""
  let wordExtra := if unitary then " K hquad e f" else ""
  let primal := "Feit.Source" ++ branch ++ "ConcretePrimalR7."
  let source := "Feit.Source" ++ branch
  let covarianceArgs := "F L p d n lam hn hLang" ++ extra ++
    (if unitary then " f hq" else "") ++
    " psi_DL U_DL hCovariance hConjugacy hEquivariance b b k k c c hc hc"
  #[(`W, "Feit.ScalarLabelOrbitWeightsR6.sourceWeights L (" ++ frobenius ++ " F L) d n lam"),
    (`hW, source ++ "CentralizerLangR7.orbit_fibers F L d n lam"),
    (`DLData, source ++ "ConcreteDualR7.datum F L d n lam hn W hW"),
    (`eUpper, primal ++ "standardEquiv F L d n lam hn W hW hLang" ++ extra),
    (`eLower, primal ++ "lowerStandardEquiv F L d n lam hn W hW hLang" ++ extra),
    (`Nsrc, if unitary then "CenteredStandardSpecialUnitaryR3.standardSU F K hquad n"
      else "Matrix.SpecialLinearGroup (Fin n) F"),
    (`finiteUpperOriginal, "(show Finite Nsrc from Finite.of_equiv (rationalGroup F L DLData false) eUpper.toEquiv)"),
    (`MM, (if unitary then "Feit.SourceUnitaryRationalSubgroupR6.rationalM" else "Feit.SourceLinearRationalWeightSubgroupR6.rationalM") ++ " F L d n lam hn hLang" ++ extra ++ " W"),
    (`finiteLowerOriginal, "(show Finite MM from Finite.of_equiv (rationalGroup F L DLData true) eLower.toEquiv)"),
    (`LL, (if unitary then "Feit.SourceUnitaryRationalSubgroupR6.rationalL" else "Feit.SourceLinearRationalWeightSubgroupR6.rationalL") ++ " F L d n lam hn hLang" ++ extra ++ " W"),
    (`sp, "Feit.Standard" ++ branch ++ "RegularExtensionR8.special " ++ extArgs),
    (`act, "Feit.Standard" ++ branch ++ "RegularExtensionR8.action " ++ extArgs),
    (`hconjugation, "Feit.Standard" ++ branch ++ "RegularExtensionR8.special_conjugation " ++ extArgs),
    (`old, source ++ "RegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang" ++ wordExtra),
    (`B0, source ++ "RegularWordCoverR8.B0 F L d n lam hn hLang" ++ extra ++ " W p old old"),
    (`BB, source ++ "RegularCharacterCoverR8.B F L d n lam hn hLang" ++ extra ++ " W p chi old old"),
    (`N, "sp.range"),
    (`normalOriginal, "Feit.EmbeddedNormalFiberCoordinatesR8.range_normal sp act hconjugation"),
    (`ee, "Feit.EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (Feit.Standard" ++
      branch ++ "RegularExtensionR8.special_injective " ++ extArgs ++ ")"),
    (`lact, source ++ "OrbitRegularCovarianceR8.lowerHom " ++ covarianceArgs),
    (`hval, source ++ "OrbitRegularCovarianceR8.lowerHom_val " ++ covarianceArgs)]

private def elabOriginalText (text : String) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term text with
    | .ok stx => pure stx
    | .error message => throwError "Original term parse failed: {message}"
  let value ← elabTermEnsuringType stx none (catchExPostpone := false)
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  if value.hasMVar || value.hasSorry then
    throwError "Original term retained unresolved metavariables or recovered sorry"
  check value
  return value

private partial def withAliasTerms (terms : List (Name × String)) (bindings : Bindings)
    (next : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  match terms with
  | [] => next bindings
  | (name, text) :: rest =>
    if bindings.any (fun row => row.1 == name) then
      throwError "Original alias would shadow a retained witness: {name}"
    let value ← elabOriginalText text
    withNamedValue name value bindings fun current => withAliasTerms rest current next

def withOriginalAliases (unitary : Bool) (bindings : Bindings)
    (next : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) :=
  withAliasTerms (originalAliasTerms unitary).toList bindings fun current => do
    let branch := if unitary then "Unitary" else "Linear"
    withAppliedDeclaration ("Feit.SourceNoGraphConstantActionR36." ++ branch ++ ".lowerEquiv").toName
        current #[] #[] #[] fun current lowerTerm =>
      withNamedValue `lower lowerTerm current next

/- The first two checks can now elaborate the exact existing selection and
   lower-invariance fragments followed by their resulting proof names.
   The trace/cover continuation additionally needs the concrete Dprojection
   recipe, the original BDR/DL clauses, and derived same-label properness.
   This fragment deliberately introduces none of those as untyped or arbitrary
   hypotheses and therefore is not yet a complete four-check command. -/

private def selectionCheckText : String := r#"let pre : (MM → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (rationalGroup F L DLData true → cyclotomicClosure) :=
  { toFun := fun t m => t (eLower m)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
let post : (rationalGroup F L DLData false → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (Nsrc → cyclotomicClosure) :=
  { toFun := fun t g => t (eUpper.symm g)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
let R_original := post.comp ((U_DL.induction DLData).comp pre)
let rank := U_DL.splitRank DLData true + U_DL.splitRank DLData false
have hpull : (pullbackIrr eLower beta).closureValue =
    fun m => beta.realization.closureCharacter (eLower m) := by
  funext m
  change (pullbackIrr eLower beta).closureValue m = beta.closureValue (eLower m)
  apply Subtype.ext
  simp only [Irr.closureValue_coe, pullbackIrr_apply]
have hSigned_original : ∀ g : Nsrc, chi g =
    (-1 : ℂ) ^ rank * (R_original beta.realization.closureCharacter g : ℂ) := by
  intro g
  have h := hSelectedSigned (eUpper.symm g)
  rw [MulEquiv.apply_symm_apply, hpull] at h
  simpa [R_original, pre, post, ClassicalBlockRationalDLInterfaceR7.sign, rank] using h
hSigned_original"#

private def lowerCheckText : String := r#"have hfix : ∀ v : BB, Irr.automorphism (act v.val) chi = chi :=
  fun v => v.property.1
have hbeta := SelectedGraphLowerInvariantR36.selected_lower_invariant
  sp act hconjugation MM B0 BB inf_le_right lact hval lower
  (by intro u; exact congrArg Subtype.val (lower_to_normal_original u))
  chi beta hwhole hfix
hbeta"#

def firstTwoOriginalChecks (unitary : Bool) : TermElabM (Array Expr) :=
  withOriginalContext unitary fun inherited =>
    withOriginalAliases unitary inherited fun _ => do
      let selectionProof ← elabOriginalText selectionCheckText
      let lowerProof ← elabOriginalText lowerCheckText
      return #[selectionProof, lowerProof]


/- WORK ONLY: append inside the inherited-context namespace. These are
   definitions and applications of retained native declarations, not inputs. -/
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Feit.AlgebraicSchemeActionR8 Feit.ClassicalCompactSupportInterfaceR8
open Feit.WeightedScalarStabilizerR6

local instance diagnosticOverFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance diagnosticGroupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private def geometryAliasTerms (unitary : Bool) : Array (Name × String) :=
  let branch := if unitary then "Unitary" else "Linear"
  let extArgs := if unitary then "F K hquad n p" else "F n p"
  let extra := if unitary then " K hquad e" else ""
  let source := "Feit.Source" ++ branch
  let named := "(F := F) (L := L) " ++ (if unitary then "(K := K) (hquad := hquad) (e := e) " else "") ++
    "(n := n) (p := p) (f := f) (hq := hq)"
  #[(`branchSign, if unitary then "true" else "false"),
    (`originalPhi, if unitary then "inverseFrobenius F L" else "scalarFrobenius F L"),
    (`WF, "W ∘ (" ++ source ++ "FixedReindexR6.indexEquiv F L d n lam).symm"),
    (`C0, if unitary then "Feit.SourceUnitaryLangDescentR6.solution F L d n lam hn hLang"
      else "Feit.SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang"),
    (`g0, source ++ "WholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang" ++ extra),
    (`y0, source ++ "FixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang" ++ extra ++ " g0"),
    (`Y, if unitary then "Feit.FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom (l.val * y0).val"
      else "Feit.FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (Matrix.SpecialLinearGroup.toGL (l.val * y0))"),
    (`reg, "Feit.Standard" ++ branch ++ "RegularExtensionR8.regular " ++ extArgs),
    (`H, "((LL.map reg).subgroupOf B0)"),
    (`Frob, "CategoryTheory.End.of (Feit.SpecialLinearPolynomialSchemeR8.word L (Fin n) p f branchSign 1)"),
    (`eta0, if unitary then "Feit.StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq"
      else "Feit.StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq"),
    (`eta, "Feit.SourceMixedFiberCoordinatesR8." ++ branch ++ ".embedding " ++ named),
    (`embedding_special_original, "Feit.SourceMixedFiberCoordinatesR8." ++ branch ++ ".embedding_special " ++ named),
    (`hPreimageOriginal, source ++ "OrbitRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang" ++
      (if unitary then " K hquad e f hq" else "") ++ " b k c hc b k c hc chi"),
    (`lowerParameter, source ++ "OrbitSimultaneousDualR7.lowerParameter F L p d n lam hn"),
    (`selectedSeries, "Feit.ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi_DL U_DL DLData MM eLower lowerParameter"),
    (`rationalM_proper_original, if unitary then
      "Feit.SourceUnitaryRationalProperR6.rationalM_proper F L d n lam hn hLang K hquad e W hn3"
      else "Feit.SourceLinearRationalWeightSubgroupR6.rationalM_proper F L d n lam hn hLang W")]

/-- Select a native application's argument by its declaration binder, retaining
the exact expression rather than reconstructing a large Geometry telescope. -/
private def applicationArgument (application : Expr) (wanted : Name) : MetaM Expr := do
  let fn := application.getAppFn
  unless fn.isConst do throwError "Expected native constant application"
  let mut type ← inferType fn
  for arg in application.getAppArgs do
    type ← whnf type
    match type with
    | .forallE name _ body _ =>
      if name == wanted then return arg
      type := body.instantiate1 arg
    | _ => throwError "Unexpected native application telescope"
  throwError "Native argument {wanted} not found"

private def withActualTraceGeometry (bindings : Bindings)
    (next : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  let some (_, traceProof) := bindings.find? (fun row => row.1 == `original_normal_trace_original)
    | throwError "Missing same original trace proof"
  forallTelescope (← inferType traceProof) fun xs body => do
    unless xs.size == 1 && body.isAppOfArity ``Eq 3 do
      throwError "Unexpected actual normal-trace type"
    let lhs := body.getAppArgs[1]!
    unless lhs.getAppFn.isConstOf ``Feit.ClassicalCompactSupportInterfaceR8.eulerTrace do
      throwError "Original trace is not the retained same-C Euler trace"
    let geometry ← applicationArgument lhs `X
    if geometry.containsFVar xs[0]!.fvarId! then
      throwError "Geometry unexpectedly depends on the evaluated normal point"
    withNamedValue `Xfix geometry bindings next

def withOriginalGeometryAliases (unitary : Bool) (bindings : Bindings)
    (next : Bindings → TermElabM (Array Expr)) : TermElabM (Array Expr) := do
  withAliasTerms (geometryAliasTerms unitary).toList bindings fun current => do
    let actionNamespace := "Feit.SourceNoGraphConstantActionR36." ++ (if unitary then "Unitary" else "Linear") ++ "."
    withAppliedDeclaration (actionNamespace ++ "restrictedAction").toName current #[] #[] #[] fun current value =>
      withNamedValue `restricted value current fun current =>
        withAppliedDeclaration (actionNamespace ++ "originalNormal").toName current #[] #[] #[] fun current value =>
          withNamedValue `onOriginal value current fun current =>
            withAliasTerms [(`originalMap, "(Feit.OddDualityFiberGeometryR2.normalInclusion N BB).comp (ee.prodCongr lower).toMonoidHom")]
              current fun current => withActualTraceGeometry current next

private def projectionPrefixText : String := r#"/- WORK ONLY: inside the SAME inherited Fiber/selection/action context.
   eta0 is the original finite-point embedding; ee/lower are the actual
   range/intersection equivalences. WF/Y/C0 are literal original aliases.
   This is a concrete local definition, not a new Input hypothesis.
   It is uncompiled and does not claim a successful compatibility check. -/
letI : Subgroup.Normal H := hN
let jM0 := Subgroup.inclusion (inf_le_inf_left N (show BB ≤ B0 from inf_le_right))
let j0 := jM0.comp lower.toMonoidHom
let jH := (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N B0 H hNH).comp j0
let etaM := eta0.comp MM.subtype
let s0 := fun m : MM => V (jH m)
have hs0 : ∀ m : MM,
    HomogeneousQuotientTranslationsR8.Normalizes L
      (i := SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k b 1 Y C0 0)
      (etaM m) (s0 m).hom := by
  intro m
  have hh := HomogeneousLangFiberProductActionR8.normalizes_of_inner
    L eta A (fun v => V v) hs
    (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B0 (j0 m))
    (jH m) (hi (j0 m))
  have hpoint : eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B0 (j0 m)) =
      etaM m := by
    change eta (ee m.val) = eta0 m.val
    exact embedding_special_original m.val
  simpa only [hpoint] using hh
have ha0 : ∀ g : Nsrc, eta0 g ≫ Frob.hom.hom = eta0 g := by
  intro g
  have hp : eta (ee g) = eta0 g := embedding_special_original g
  have hg := hF (ee g)
  change eta (ee g) ≫ Frob.hom.hom = eta (ee g) at hg
  exact (congrArg (fun z => z ≫ Frob.hom.hom) hp.symm).trans (hg.trans hp)
have hm0 : ∀ m : MM, etaM m ≫ Frob.hom.hom = etaM m := by
  intro m
  exact ha0 m.val
"#

private def projectionInputText : String := r#"/- WORK ONLY: concrete public Input129 application after the same original
   normalizer prefix (j0/jH/etaM/s0/hs0/ha0/hm0) from projection-local-v1.
   This selected alternative avoids the private/specialized CompactSupport
   traceInput and does not introduce an arbitrary Input or an isomorphism.
   Every quotient is the actual varying construction; Qc/Tc stay constant.
   No successful elaboration is claimed. -/
let Gvary := VaryingSkewSpecialLinearLangR8.ambient L (Fin n)
let Hvary := VaryingSkewSpecialLinearLangR8.radicals L (Fin n) WF b 1 r
let Jhead := VaryingSkewSpecialLinearLangR8.head L (Fin n) WF branchSign 1
let ivary := VaryingSkewSpecialLinearLangR8.inclusions L (Fin n) p WF k b 1 Y C0 r
let ihead := VaryingSkewSpecialLinearLangR8.headInclusion L (Fin n) p WF C0 f branchSign 1
let hiClosed := fun d : Fin (r+1) =>
  SpecialLinearSkewStrictFamilyR8.inclusion_closed L (Fin n) p WF k b 1 Y C0 d.val
let hjClosed := SpecialLinearSkewStrictFamilyR8.inclusion_closed L (Fin n) p WF f branchSign 1 1 C0 1
let hft := SpecialLinearStrictAlgebraicR8.ambient_locallyOfFiniteType L (Fin n)
let hqc := SpecialLinearStrictAlgebraicR8.ambient_quasiCompact L (Fin n)
let haff := SpecialLinearStrictAlgebraicR8.ambient_isAffine L (Fin n)
let hHft := fun d : Fin (r+1) =>
  SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L (Fin n) WF b 1 d.val
let hHqc := fun d : Fin (r+1) =>
  SpecialLinearSkewStrictFamilyR8.group_quasiCompact L (Fin n) WF b 1 d.val
let hJft := SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L (Fin n) WF branchSign 1 1
let hJqc := SpecialLinearSkewStrictFamilyR8.group_quasiCompact L (Fin n) WF branchSign 1 1
let Qvary := VaryingSkewLangReductionR8.radicalQuotient L (Fin n) p WF k b 1 Y C0 r hQuotient
let Rhead := VaryingSkewLangReductionR8.headQuotient L (Fin n) p WF C0 f branchSign 1 hQuotient
let sigma0 := A (CyclicQuotientActionExtension.powerElement H x)
let psi0 := VaryingSkewSpecialLinearLangR8.psi L (Fin n) p k b 1 Y
have hpower0 : psi0 ^ (r+1) = Frob ≫ sigma0.hom := by
  have hp := hpower
  dsimp only [StandardRegularPrimeSchemeR8.Linear.morphism,
    StandardRegularPrimeSchemeR8.Unitary.morphism, CategoryTheory.End.of] at hp
  change psi0 ^ (r+1) = Frob ≫ sigma0.hom at hp
  exact hp
let wrap0 := VaryingSkewSpecialLinearLangR8.wrap L (Fin n) p WF k b 1 Y C0 f branchSign 1 r sigma0 hpower0
let steps0 := VaryingSkewSpecialLinearLangR8.steps L (Fin n) p WF k b 1 r
let hwrap := SpecialLinearSkewStrictWrapR8.wrap_square L (Fin n) p WF k b 1 Y C0 f branchSign 1 r sigma0 hpower0
let hsteps := fun d : Fin r => SpecialLinearSkewStrictFamilyR8.transition_square L (Fin n) p WF k b 1 Y C0 d.val
let originalStep := VaryingSkewLangReductionR8.originalStep L (Fin n) p WF k b 1 Y C0 f branchSign 1 r
let originalSquare := VaryingSkewLangReductionR8.original_square L (Fin n) p WF k b 1 Y C0 f branchSign 1 r
let Qproduct := VaryingSkewSpecialLinearLangR8.sourceQuotient L (Fin n) p WF k b 1 Y C0 r hQuotient
let Rproduct := VaryingSkewSpecialLinearLangR8.targetQuotient L (Fin n) p WF k b 1 Y C0 f branchSign 1 r hQuotient
let Pproduct := VaryingSkewSpecialLinearLangR8.intersectionQuotient L (Fin n) p WF k b 1 Y C0 f branchSign 1 r hQuotient
let Sproduct := VaryingSkewLangReductionR8.intersectionProductQuotient L (Fin n) p WF k b 1 Y C0 f branchSign 1 r hQuotient
let cH := fun d : Fin (r+1) => fun m : MM =>
  SpecialLinearVaryingImageNormalizerR8.action L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 d.val m
let cHead := fun m : MM =>
  SpecialLinearVaryingImageNormalizerR8.targetAction L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 f branchSign 1 m
let hcH := fun d : Fin (r+1) =>
  SpecialLinearVaryingImageNormalizerR8.normalizes L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 d.val
let hcHead := SpecialLinearVaryingImageNormalizerR8.target_normalizes_fixed
  L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 f branchSign 1 hm0
let iProduct := VaryingSkewSpecialLinearLangR8.radicalInclusion L (Fin n) p WF k b 1 Y C0 r
let jProduct := VaryingSkewSpecialLinearLangR8.targetInclusion L (Fin n) p WF k b 1 Y C0 f branchSign 1 r
let hiProduct := VaryingSkewSpecialLinearLangR8.radicalInclusion_closed L (Fin n) p WF k b 1 Y C0 r
let hjProduct := VaryingSkewSpecialLinearLangR8.targetInclusion_closed L (Fin n) p WF k b 1 Y C0 f branchSign 1 r
let hpft := ConstantSkewSpecialLinearLangR8.ambient_finiteType L (Fin n) r
let hpqc := ConstantSkewSpecialLinearLangR8.ambient_quasiCompact L (Fin n) r
let hpaff := ConstantSkewSpecialLinearLangR8.ambient_affine L (Fin n) r
have hOrbitProduct : LocallyClosedSchemeFactorR8.Factorization
    (HomogeneousQuotientIntersectionMapR8.orbit L iProduct jProduct Qproduct Rproduct Pproduct).left := by
  have he := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq L iProduct jProduct
    Qproduct Rproduct hiProduct hjProduct hpft hpqc hpaff hQuotient
  exact he ▸ HomogeneousQuotientOrbitR8.canonicalFactor L iProduct jProduct hiProduct hjProduct
    hpft hpqc hpaff hQuotient Qproduct Rproduct
    (SpecialLinearFiniteProductIntegralR8.product_reduced L (Fin n) ⟨0, hn⟩ (Fin (r+1))) hOrbit
have hOrbitOriginal : LocallyClosedSchemeFactorR8.Factorization
    (HomogeneousQuotientSkewOrbitCoordinatesR8.initialOrbit L r Gvary Hvary Jhead ivary ihead
      hiClosed hjClosed hft hqc haff hQuotient Qvary Rhead).left := by
  have he := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq L (ivary 0) ihead
    (Qvary 0) Rhead (hiClosed 0) hjClosed hft hqc haff hQuotient
  change LocallyClosedSchemeFactorR8.Factorization
    (HomogeneousQuotientIntersectionMapR8.orbit L (ivary 0) ihead (Qvary 0) Rhead
      (HomogeneousQuotientOrbitR8.intersectionQuotient L (ivary 0) ihead
        (hiClosed 0) hjClosed hft hqc haff hQuotient)).left
  rw [← he]
  exact HomogeneousQuotientOrbitR8.canonicalFactor L (ivary 0) ihead (hiClosed 0) hjClosed
    hft hqc haff hQuotient (Qvary 0) Rhead
    (SpecialLinearPolynomialQuotientR8.ambient_reduced L (Fin n) ⟨0, hn⟩) hOrbit
let Dprojection := ProperLeviProjectionInputR35.traceInput (N := Nsrc) (M := MM)
  L r Gvary Hvary Jhead ivary ihead hiClosed hjClosed hft hqc haff
  hHft hHqc hJft hJqc hQuotient Qvary Rhead sigma0 psi0 wrap0 steps0 hwrap hsteps
  Frob originalStep originalSquare hpower0 Qproduct Rproduct Pproduct Sproduct hProduct
  eta0 etaM ha0 hm0 cH cHead hcH hcHead hOrbitProduct hOrbitOriginal
"#

private def rawCoverText : String := r#"/- WORK ONLY: append after the exact selection/lower proofs and concrete
   Input129 local construction in the inherited context. The only new binders
   below are the existing original orbit guard and precise published clauses.
   No action, comparison result, lower invariance, properness or D is assumed. -/
have hrange : ∀ a g, ee (act a g) = conjugationAction N a (ee g) := by
  intro a g
  apply Subtype.ext
  exact hconjugation a g
fun (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hInt : IntegerTraceInput C)
    (hNonSingle : ¬∃ c : Lˣ,
      c ∈ WeightedScalarStabilizerR6.support (weight L originalPhi d n lam) ∧
      ∀ a ∈ WeightedScalarStabilizerR6.support (weight L originalPhi d n lam),
        c⁻¹ * a ∈ WeightedScalarStabilizerR6.stabilizer (weight L originalPhi d n lam))
    (bdShift : ℕ)
    (hBDR_original : ∀ theta : Irr MM, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract (eulerTrace C Xfix ell onOriginal)
        (theta : MM → ℂ) = fun g => (-1 : ℂ)^bdShift *
          FiniteBimoduleContractionR8.contract
            (eulerTrace C Dprojection.source ell Dprojection.sourceAction) (theta : MM → ℂ) g)
    (hDL_original : ∀ theta : Irr MM, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C Dprojection.target ell Dprojection.targetAction) (theta : MM → ℂ) =
          fun g => (R_original theta.realization.closureCharacter g : ℂ))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) =>
  have htrace : (fun z => eulerTrace C Xfix ell restricted (originalMap z)) =
      eulerTrace C Xfix ell onOriginal := by
    funext z
    exact (original_normal_trace_original z).symm
  have hBDR_restricted := fun (theta : Irr MM) (htheta : theta ∈ selectedSeries) =>
    (congrArg (fun tc => FiniteBimoduleContractionR8.contract tc (theta : MM → ℂ)) htrace).trans
      (hBDR_original theta htheta)
  have hProperOriginal : MM < ⊤ := by
    obtain ⟨i, j, hij⟩ := SourceOriginalLeviGeometryR8.orbit_separation
      L originalPhi d n lam hn hNonSingle
    exact rationalM_proper_original i j hij
  have hproper : N ⊓ BB < N := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have htop : MM = ⊤ := by
      apply top_unique
      intro u _
      have hu : sp u ∈ N ⊓ BB := by
        rw [heq]
        exact ⟨u, rfl⟩
      have hpre : u ∈ BB.comap sp := hu.2
      have hp : BB.comap sp = MM := hPreimageOriginal
      rw [hp] at hpre
      exact hpre
    exact hProperOriginal.ne htop
  SourceNoGraphComparisonCoverR36.exists_cover_of_bdr_projection
    N BB ee lower act hrange chi beta (Fact.out : p.Prime)
    C hSupport hIso hInt ell Xfix restricted hC_original hdiag_original
    Dprojection R_original selectedSeries hseries bdShift rank
    hBDR_restricted hDL_original hSigned_original hproper hfix hbeta hfields hBrauer
"#

/-- Four phases under one native Fiber and one beta selection per branch.
The fourth phase consumes the exact same selected data and derives the whole
cover from the stated raw BDR/DL inputs on the concrete projection carrier. -/
def allOriginalChecks (unitary : Bool) : TermElabM (Array Expr) :=
  withOriginalContext unitary fun inherited =>
    withOriginalAliases unitary inherited fun current =>
      withOriginalGeometryAliases unitary current fun _ => do
        let selectionProof ← elabOriginalText selectionCheckText
        let lowerProof ← elabOriginalText lowerCheckText
        let traceProof ← elabOriginalText r#"show
            (fun z => eulerTrace C Xfix ell restricted (originalMap z)) =
              eulerTrace C Xfix ell onOriginal from by
          funext z
          exact (original_normal_trace_original z).symm"#
        let selectionPrelude := selectionCheckText.dropEnd "hSigned_original".length |>.toString
        let lowerPrelude := lowerCheckText.dropEnd "hbeta".length |>.toString
        let projectionBody := projectionPrefixText ++ "\n" ++ projectionInputText ++ "\n" ++ rawCoverText
        let typedProjection := "fun (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L) =>\n" ++
          String.intercalate "\n" (projectionBody.splitOn "\n" |>.map fun line => "  " ++ line)
        let coverProof ← elabOriginalText (selectionPrelude ++ "\n" ++ lowerPrelude ++ "\n" ++ typedProjection)
        return #[selectionProof, lowerProof, traceProof, coverProof]

def prepareOriginalChecks (unitary : Bool) : TermElabM Unit := do
  let cached := originalProofCache.getState (← getEnv)
  if cached.any (fun entry => entry.unitary == unitary) then
    throwError "Original witnesses must not be constructed twice for a sign"
  let branch := if unitary then "Unitary" else "Linear"
  let fiber := ("Feit.SourceNoGraphFiberDataR36." ++ branch ++ ".exists_same_word_fiber_data").toName
  let info ← getConstInfo fiber
  let proofs ← allOriginalChecks unitary
  unless proofs.size == 4 do throwError "Original compatibility phase count changed"
  let proofs ← proofs.mapM fun proof => do
    let proof ← instantiateMVars proof
    if proof.hasMVar || proof.hasFVar || proof.hasSorry then
      throwError "Only closed original proof terms may be cached"
    return proof
  let entry : CachedOriginalBranch := ⟨unitary, info.levelParams, proofs⟩
  modifyEnv fun env => originalProofCache.modifyState env (fun entries => entries.push entry)

def cachedOriginalPhase (unitary : Bool) (index : Nat) :
    TermElabM (Name × List Name × Expr) := do
  let entries := (originalProofCache.getState (← getEnv)).filter
    (fun entry => entry.unitary == unitary)
  unless entries.size == 1 do throwError "Expected exactly one cached original branch"
  let some entry := entries[0]? | throwError "Missing original branch cache"
  unless entry.proofs.size == 4 do throwError "Cached original phase count changed"
  let branch := if unitary then "Unitary" else "Linear"
  let fiber := ("Feit.SourceNoGraphFiberDataR36." ++ branch ++ ".exists_same_word_fiber_data").toName
  let info ← getConstInfo fiber
  unless entry.levelParams == info.levelParams do
    throwError "Cached original universe parameters changed"
  let phases := #["selection", "lower_invariance", "normal_trace", "common_cover"]
  let some phase := phases[index]? | throwError "Unexpected original phase index"
  let some proof := entry.proofs[index]? | throwError "Missing cached original phase"
  if proof.hasMVar || proof.hasFVar || proof.hasSorry then
    throwError "Cached original proof is not closed"
  let declaration := ("Feit.Resume36NoGraphOriginalCompatibilityR36." ++ branch ++ "." ++ phase).toName
  return (declaration, entry.levelParams, proof)

/-- Each phase receives its own command budget and the identical cached proof.
The only theorem insertion is the synchronous kernel addition in validateClosed. -/
def validateOriginalPhase (unitary : Bool) (index : Nat) : TermElabM Unit := do
  let (declaration, levelParams, proof) ← cachedOriginalPhase unitary index
  validateClosed declaration levelParams proof

/- Diagnostic-only lossless reporting. No theorem, witness or kernel code changes.
   Pointer identity caches live nodes; complete constructor wires intern exact
   structural duplicates without discarding binder or metadata fields. -/
namespace OriginalExprReport

private def tagged (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[Json.str tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => tagged "anonymous"
  | .str parent text => tagged "str" #[nameJson parent, toJson text]
  | .num parent number => tagged "num" #[nameJson parent, toJson number]

private partial def readName : Json → Except String Name
  | .arr #[.str "anonymous"] => return .anonymous
  | .arr #[.str "str", parent, .str text] => return .str (← readName parent) text
  | .arr #[.str "num", parent, number] => return .num (← readName parent) (← fromJson? number)
  | _ => throw "Invalid exact Name constructor"

private def levelJson : Level → Except String Json
  | .zero => return tagged "zero"
  | .succ level => return tagged "succ" #[← levelJson level]
  | .max left right => return tagged "max" #[← levelJson left, ← levelJson right]
  | .imax left right => return tagged "imax" #[← levelJson left, ← levelJson right]
  | .param name => return tagged "param" #[nameJson name]
  | .mvar _ => throw "Universe metavariable in closed original report"

private partial def readLevel : Json → Except String Level
  | .arr #[.str "zero"] => return .zero
  | .arr #[.str "succ", level] => return .succ (← readLevel level)
  | .arr #[.str "max", left, right] => return .max (← readLevel left) (← readLevel right)
  | .arr #[.str "imax", left, right] => return .imax (← readLevel left) (← readLevel right)
  | .arr #[.str "param", name] => return .param (← readName name)
  | _ => throw "Invalid or unresolved universe constructor"

private def sliceJson (slice : Substring.Raw) : Json :=
  Json.arr #[toJson slice.str, toJson slice.startPos.byteIdx, toJson slice.stopPos.byteIdx]

private def readSlice : Json → Except String Substring.Raw
  | .arr #[.str text, start, stop] =>
    return ⟨text, ⟨← fromJson? start⟩, ⟨← fromJson? stop⟩⟩
  | _ => throw "Invalid exact raw substring"

private def sourceInfoJson : SourceInfo → Json
  | .none => tagged "none"
  | .synthetic start stop canonical =>
    tagged "synthetic" #[toJson start.byteIdx, toJson stop.byteIdx, toJson canonical]
  | .original leading start trailing stop =>
    tagged "original" #[sliceJson leading, toJson start.byteIdx,
      sliceJson trailing, toJson stop.byteIdx]

private def readSourceInfo : Json → Except String SourceInfo
  | .arr #[.str "none"] => return .none
  | .arr #[.str "synthetic", start, stop, canonical] =>
    return .synthetic ⟨← fromJson? start⟩ ⟨← fromJson? stop⟩ (← fromJson? canonical)
  | .arr #[.str "original", leading, start, trailing, stop] =>
    return .original (← readSlice leading) ⟨← fromJson? start⟩
      (← readSlice trailing) ⟨← fromJson? stop⟩
  | _ => throw "Invalid exact source information"

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace name => tagged "namespace" #[nameJson name]
  | .decl name fields => tagged "decl" #[nameJson name, toJson fields]

private def readPreresolved : Json → Except String Syntax.Preresolved
  | .arr #[.str "namespace", name] => return .namespace (← readName name)
  | .arr #[.str "decl", name, fields] => return .decl (← readName name) (← fromJson? fields)
  | _ => throw "Invalid exact preresolved identifier"

private partial def syntaxJson : Syntax → Json
  | .missing => tagged "missing"
  | .node info kind args =>
    tagged "node" #[sourceInfoJson info, nameJson kind, .arr (args.map syntaxJson)]
  | .atom info text => tagged "atom" #[sourceInfoJson info, toJson text]
  | .ident info raw name preresolved => tagged "ident" #[sourceInfoJson info,
    sliceJson raw, nameJson name, .arr (preresolved.toArray.map preresolvedJson)]

private partial def readSyntax : Json → Except String Syntax
  | .arr #[.str "missing"] => return .missing
  | .arr #[.str "node", info, kind, .arr args] =>
    return .node (← readSourceInfo info) (← readName kind) (← args.mapM readSyntax)
  | .arr #[.str "atom", info, .str text] => return .atom (← readSourceInfo info) text
  | .arr #[.str "ident", info, raw, name, .arr preresolved] =>
    return .ident (← readSourceInfo info) (← readSlice raw) (← readName name)
      (← preresolved.toList.mapM readPreresolved)
  | _ => throw "Invalid exact Syntax constructor"

private def dataValueJson : DataValue → Json
  | .ofString text => tagged "string" #[toJson text]
  | .ofBool value => tagged "bool" #[toJson value]
  | .ofName name => tagged "name" #[nameJson name]
  | .ofNat value => tagged "nat" #[toJson value]
  | .ofInt value => tagged "int" #[toJson value]
  | .ofSyntax stx => tagged "syntax" #[syntaxJson stx]

private def readDataValue : Json → Except String DataValue
  | .arr #[.str "string", .str text] => return .ofString text
  | .arr #[.str "bool", value] => return .ofBool (← fromJson? value)
  | .arr #[.str "name", name] => return .ofName (← readName name)
  | .arr #[.str "nat", value] => return .ofNat (← fromJson? value)
  | .arr #[.str "int", value] => return .ofInt (← fromJson? value)
  | .arr #[.str "syntax", stx] => return .ofSyntax (← readSyntax stx)
  | _ => throw "Invalid exact metadata value"

private def metadataJson (data : MData) : Json :=
  .arr (data.entries.toArray.map fun (name, value) =>
    .arr #[nameJson name, dataValueJson value])

private def readMetadata (json : Json) : Except String MData := do
  let .arr entries := json | throw "Invalid metadata entry list"
  let entries ← entries.toList.mapM fun entry => do
    let .arr #[name, value] := entry | throw "Invalid metadata entry"
    return (← readName name, ← readDataValue value)
  return ⟨entries⟩

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private def readBinder : Json → Except String BinderInfo
  | .str "default" => return .default
  | .str "implicit" => return .implicit
  | .str "strictImplicit" => return .strictImplicit
  | .str "instImplicit" => return .instImplicit
  | _ => throw "Invalid binder annotation"

/-- The native pointer map retains its Expr keys. It never merges merely
    alpha-equivalent expressions or Syntax values with different source info. -/
private unsafe def visit (expression : Expr)
    (seen : Lean.PtrMap Expr Nat × Std.HashMap String Nat) (nodes : Array Json) :
    Except String (Nat × (Lean.PtrMap Expr Nat × Std.HashMap String Nat) × Array Json) := do
  if let some index := seen.1.find? expression then return (index, seen, nodes)
  let mut seen := seen
  let mut nodes := nodes
  let node ← match expression with
    | .bvar index => pure (tagged "bvar" #[toJson index])
    | .fvar _ => throw "Free variable in original report"
    | .mvar _ => throw "Metavariable in original report"
    | .sort level => do
      let encoded ← levelJson level
      pure (tagged "sort" #[encoded])
    | .const name levels => do
      let encoded ← levels.toArray.mapM levelJson
      pure (tagged "const" #[nameJson name, .arr encoded])
    | .app fn arg => do
      let (fn, nextSeen, nextNodes) ← visit fn seen nodes
      seen := nextSeen; nodes := nextNodes
      let (arg, nextSeen, nextNodes) ← visit arg seen nodes
      seen := nextSeen; nodes := nextNodes
      pure (tagged "app" #[toJson fn, toJson arg])
    | .lam name domain body binder => do
      let (domain, nextSeen, nextNodes) ← visit domain seen nodes
      seen := nextSeen; nodes := nextNodes
      let (body, nextSeen, nextNodes) ← visit body seen nodes
      seen := nextSeen; nodes := nextNodes
      pure (tagged "lam" #[nameJson name, toJson domain, toJson body, binderJson binder])
    | .forallE name domain body binder => do
      let (domain, nextSeen, nextNodes) ← visit domain seen nodes
      seen := nextSeen; nodes := nextNodes
      let (body, nextSeen, nextNodes) ← visit body seen nodes
      seen := nextSeen; nodes := nextNodes
      pure (tagged "forall" #[nameJson name, toJson domain, toJson body, binderJson binder])
    | .letE name type value body nondep => do
      let (type, nextSeen, nextNodes) ← visit type seen nodes
      seen := nextSeen; nodes := nextNodes
      let (value, nextSeen, nextNodes) ← visit value seen nodes
      seen := nextSeen; nodes := nextNodes
      let (body, nextSeen, nextNodes) ← visit body seen nodes
      seen := nextSeen; nodes := nextNodes
      pure (tagged "let" #[nameJson name, toJson type, toJson value, toJson body, toJson nondep])
    | .lit (.natVal value) => pure (tagged "natLit" #[toJson value])
    | .lit (.strVal value) => pure (tagged "strLit" #[toJson value])
    | .mdata data body => do
      let (body, nextSeen, nextNodes) ← visit body seen nodes
      seen := nextSeen; nodes := nextNodes
      pure (tagged "mdata" #[metadataJson data, toJson body])
    | .proj typeName index body => do
      let (body, nextSeen, nextNodes) ← visit body seen nodes
      seen := nextSeen; nodes := nextNodes
      pure (tagged "proj" #[nameJson typeName, toJson index, toJson body])
  let key := node.compress
  if let some index := seen.2.get? key then
    return (index, (seen.1.insert expression index, seen.2), nodes)
  if nodes.size ≥ 100000 then throw "Original report exceeds its 100000-node bound"
  let index := nodes.size
  return (index, (seen.1.insert expression index, seen.2.insert key index), nodes.push node)

private def readRef (prior : Array Expr) (json : Json) : Except String Expr := do
  let index : Nat ← fromJson? json
  let some expression := prior[index]?
    | throw "Forward, cyclic or dangling expression reference"
  return expression

private def readNode (prior : Array Expr) : Json → Except String Expr
  | .arr #[.str "bvar", index] => return .bvar (← fromJson? index)
  | .arr #[.str "sort", level] => return .sort (← readLevel level)
  | .arr #[.str "const", name, .arr levels] =>
    return .const (← readName name) (← levels.toList.mapM readLevel)
  | .arr #[.str "app", fn, arg] => return .app (← readRef prior fn) (← readRef prior arg)
  | .arr #[.str "lam", name, domain, body, binder] =>
    return .lam (← readName name) (← readRef prior domain) (← readRef prior body) (← readBinder binder)
  | .arr #[.str "forall", name, domain, body, binder] =>
    return .forallE (← readName name) (← readRef prior domain) (← readRef prior body) (← readBinder binder)
  | .arr #[.str "let", name, type, value, body, nondep] =>
    return .letE (← readName name) (← readRef prior type) (← readRef prior value)
      (← readRef prior body) (← fromJson? nondep)
  | .arr #[.str "natLit", value] => return .lit (.natVal (← fromJson? value))
  | .arr #[.str "strLit", .str value] => return .lit (.strVal value)
  | .arr #[.str "mdata", data, body] => return .mdata (← readMetadata data) (← readRef prior body)
  | .arr #[.str "proj", typeName, index, body] =>
    return .proj (← readName typeName) (← fromJson? index) (← readRef prior body)
  | _ => throw "Unknown, open or unsupported expression constructor"

private unsafe def encodeDag (expression : Expr) : Except String Json := do
  let (root, _, nodes) ← visit expression
    (Lean.mkPtrMap (α := Expr) (β := Nat), Std.HashMap.emptyWithCapacity) #[]
  return .arr #[toJson root, .arr nodes]

private def decodeDag (json : Json) : Except String Expr := do
  let .arr #[root, .arr nodes] := json | throw "Invalid expression DAG"
  if nodes.isEmpty || nodes.size > 100000 then throw "Invalid expression DAG size"
  let mut prior : Array Expr := #[]
  for node in nodes do prior := prior.push (← readNode prior node)
  let root : Nat ← fromJson? root
  unless root + 1 == nodes.size do throw "DAG root is not the final node"
  let some expression := prior[root]? | throw "Missing expression DAG root"
  if expression.hasMVar || expression.hasFVar || expression.hasSorry || expression.hasLooseBVars then
    throw "Decoded original report is not a closed, sorry-free expression"
  return expression

/-- The wire itself is parsed and decoded, then re-encoded with all constructor
    fields intact. This strengthens Expr.equal, which alone is not used to
    establish preservation of metadata Syntax source positions. -/
private unsafe def render (declaration : Name) (levelParams : List Name)
    (kind : String) (expression : Expr) : Except String String := do
  if expression.hasMVar || expression.hasFVar || expression.hasSorry || expression.hasLooseBVars then
    throw "Stored original report is not closed and sorry-free"
  let graph ← encodeDag expression
  let wire := tagged "lean-expr-dag-v1" #[nameJson declaration,
    .arr (levelParams.toArray.map nameJson), toJson kind, graph]
  let rendered := wire.compress
  if rendered.utf8ByteSize > 3145728 then throw "Original report exceeds its 3 MiB bound"
  let parsed ← Json.parse rendered
  let .arr #[.str "lean-expr-dag-v1", name, .arr levels, .str parsedKind, parsedGraph] := parsed
    | throw "Invalid original report envelope"
  let parsedName ← readName name
  let parsedLevels ← levels.toList.mapM readName
  unless parsedName == declaration && parsedLevels == levelParams && parsedKind == kind do
    throw "Original report identity or inherited universe parameters changed"
  let decoded ← decodeDag parsedGraph
  unless Expr.equal decoded expression do throw "Decoded report differs from stored theorem root"
  let reencoded ← encodeDag decoded
  unless reencoded.compress == graph.compress do
    throw "Lossless constructor/metadata/backreference round-trip failed"
  unless parsed.compress == rendered do throw "JSON wire round-trip changed"
  return rendered

end OriginalExprReport

/-- A full lossless constructor report for the identical kernel-added root.
    This does not call the delaborator or add any theorem to the environment. -/
def reportOriginalPhase (unitary : Bool) (index : Nat) (reportType : Bool) :
    TermElabM Unit := do
  let (declaration, levelParams, proof) ← cachedOriginalPhase unitary index
  let .thmInfo actual ← getConstInfo declaration
    | throwError "Original report requires an actually kernel-added theorem"
  unless actual.levelParams == levelParams && Expr.equal actual.value proof do
    throwError "Original report differs from the cached kernel-checked proof"
  let expression := if reportType then actual.type else actual.value
  let kind := if reportType then "TYPE" else "VALUE"
  let rendered ← match unsafe OriginalExprReport.render declaration levelParams kind expression with
    | .ok rendered => pure rendered
    | .error message => throwError "Lossless original report failed: {message}"
  logInfo m!"ORIGINAL_APPLICATION_{kind} {declaration}\n{rendered}"

run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.prepareOriginalChecks false
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase false 0
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 0 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 0 false
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase false 1
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 1 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 1 false
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase false 2
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 2 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 2 false
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase false 3
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 3 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase false 3 false

run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.prepareOriginalChecks true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase true 0
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 0 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 0 false
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase true 1
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 1 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 1 false
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase true 2
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 2 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 2 false
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.validateOriginalPhase true 3
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 3 true
run_cmd Lean.Elab.Command.liftTermElabM <|
  NoGraphOriginalInheritedContextR36.reportOriginalPhase true 3 false

end NoGraphOriginalInheritedContextR36
