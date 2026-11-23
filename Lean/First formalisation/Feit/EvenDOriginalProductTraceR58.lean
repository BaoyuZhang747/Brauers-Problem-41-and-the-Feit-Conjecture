import Feit.EvenDOriginalProductRegularityR58
import Feit.CompactSupportIsomorphismR8
import Feit.FiniteBimoduleContractionR8

/-! Euler trace attachment on the SAME original product Q/R/P, F/u and
normal translation action. The scheme isomorphism and its equivariance are
the existing product-locus conclusions, not additional premises. Original
regularity is transported once by ProductRegularity. The final contraction
uses the same lower group, character function and inverse-right convention.
Actual original point-coordinate changes, source-variety identification and
the common dual/series BDR application remain separate. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalProductTraceR58
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open EvenDTrialityVaryingImagesR55 EvenDOriginalProductModelsR58
open EvenDOriginalProductQuotientsR58 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientIntersectionMapR8 HomogeneousLangFiberR8
open HomogeneousQuotientTranslationsR8 ClassicalCompactSupportInterfaceR8
open EvenDOriginalProductRegularityR58

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Resolve the identity acting-group map on abstract geometries before
specializing to the concrete product quotients. -/
private theorem eulerTrace_same_group {k0 : Type} [Field k0] [IsAlgClosed k0]
    {p0 : ℕ} [CharP k0 p0] (hp0 : p0.Prime)
    (C0 : PublishedCompactSupport k0 p0) (hSupport0 : SupportInput C0)
    (hIso0 : IsomorphismTransportInput C0) (X0 Y0 : Geometry k0)
    (ell0 : CoefficientPrime p0) (e0 : X0.obj ≅ Y0.obj)
    {K0 : Type} [Group K0]
    (a0 : K0 →* Aut X0.obj) (b0 : K0 →* Aut Y0.obj)
    (he0 : ∀ g, (Aut.autMulEquivOfIso e0) (a0 g) = b0 g) :
    eulerTrace C0 X0 ell0 a0 = eulerTrace C0 Y0 ell0 b0 := by
  funext g
  exact CompactSupportIsomorphismR8.eulerTrace_isomorphism hp0 C0 hSupport0 hIso0
    X0 Y0 ell0 e0 a0 b0 (MonoidHom.id K0) he0 g

/-- Observe only stored syntax at the final application boundary. The two
comparisons are separate; no reduction, definitional equality or assignment is
performed. Metadata and binder names are ignored, all other scalar fields are
compared explicitly. A cut is inconclusive, and a structural match is not a
typing judgment. Snapshot instantiation discards its returned metavariable state. -/
private def observeTraceApplication : Lean.Elab.Tactic.TacticM Unit := do
  let mctx ← Lean.getMCtx
  let goals ← Lean.Elab.Tactic.getGoals
  let emit (s : String) : Lean.Elab.Tactic.TacticM Unit := do
    liftM (m := IO) do
      IO.eprintln ("FEIT_PRODUCT_TRACE_EXPR " ++ s)
      (← IO.getStderr).flush
  match goals.find? (fun g => !mctx.eAssignment.contains g) with
  | none => emit "status=no_unassigned_goal"
  | some g =>
    match mctx.findDecl? g with
    | none => emit "status=goal_declaration_missing"
    | some goal =>
      let lctx := goal.lctx
      let clip (s : String) : String := String.ofList (s.toList.take 160)
      let rec head : Nat → Lean.Expr → String
        | 0, _ => "head_cut"
        | fuel + 1, .app f _ => head fuel f
        | fuel + 1, .mdata _ e => head fuel e
        | _, .const n _ => "const:" ++ clip n.toString
        | _, .fvar id =>
          match lctx.find? id with
          | some d => "fvar:" ++ clip d.userName.toString ++ ":" ++ clip id.name.toString
          | none => "fvar_missing:" ++ clip id.name.toString
        | _, .mvar id => "mvar:" ++ clip id.name.toString
        | _, .bvar n => "bvar:" ++ toString n
        | _, e => toString e.ctorName
      let describe (status path : String) (depth : Nat) (lhs rhs : Lean.Expr) : String :=
        "status=" ++ status ++ " path=" ++ path ++ " depth=" ++ toString depth ++
        " left_ctor=" ++ toString lhs.ctorName ++ " right_ctor=" ++ toString rhs.ctorName ++
        " left_head=" ++ head 16 lhs ++ " right_head=" ++ head 16 rhs
      let rec firstDiff : Nat → List (String × Nat × Lean.Expr × Lean.Expr) → String
        | _, [] => "status=structural_match_modulo_metadata_and_binder_names"
        | 0, (path, depth, lhs, rhs) :: _ => describe "inconclusive_fuel_cut" path depth lhs rhs
        | fuel + 1, (path, depth, lhs, rhs) :: rest =>
          if depth > 64 then describe "inconclusive_depth_cut" path depth lhs rhs else
          if Lean.Expr.equal lhs rhs then firstDiff fuel rest else
          let child (label : String) (a b : Lean.Expr) := (path ++ label, depth + 1, a, b)
          let mismatch (reason : String) := describe ("different_" ++ reason) path depth lhs rhs
          match lhs, rhs with
          | .mdata _ a, _ => firstDiff fuel (child ".left_metadata" a rhs :: rest)
          | _, .mdata _ b => firstDiff fuel (child ".right_metadata" lhs b :: rest)
          | .bvar a, .bvar b => if a == b then firstDiff fuel rest else mismatch "bvar_index"
          | .fvar a, .fvar b => if a == b then firstDiff fuel rest else mismatch "fvar_id"
          | .mvar a, .mvar b => if a == b then firstDiff fuel rest else mismatch "mvar_id"
          | .sort a, .sort b => if a == b then firstDiff fuel rest else mismatch "sort_level"
          | .const a us, .const b vs =>
            if a == b then
              if us == vs then firstDiff fuel rest else mismatch "constant_levels"
            else mismatch "constant_name"
          | .app f a, .app g b =>
            firstDiff fuel (child ".app_fn" f g :: child ".app_arg" a b :: rest)
          | .lam _ a v bi, .lam _ b w bj =>
            if bi == bj then firstDiff fuel (child ".lam_type" a b :: child ".lam_body" v w :: rest)
            else mismatch "lambda_binder_info"
          | .forallE _ a v bi, .forallE _ b w bj =>
            if bi == bj then firstDiff fuel (child ".forall_type" a b :: child ".forall_body" v w :: rest)
            else mismatch "forall_binder_info"
          | .letE _ a v b nd, .letE _ a' v' b' nd' =>
            if nd == nd' then
              firstDiff fuel (child ".let_type" a a' :: child ".let_value" v v' :: child ".let_body" b b' :: rest)
            else mismatch "let_nondependent_flag"
          | .lit a, .lit b => if a == b then firstDiff fuel rest else mismatch "literal"
          | .proj n i a, .proj m j b =>
            if n == m then
              if i == j then firstDiff fuel (child ".proj_struct" a b :: rest)
              else mismatch "projection_index"
            else mismatch "projection_name"
          | _, _ => mismatch "constructor"
      let rec forallParts : Nat → Lean.Expr → Option (Lean.Expr × Lean.Expr)
        | 0, _ => none
        | fuel + 1, .mdata _ e => forallParts fuel e
        | _, .forallE _ domain body _ => some (domain, body)
        | _, _ => none
      match lctx.findFromUserName? `hApply, lctx.findFromUserName? `he with
      | some hApplyDecl, some heDecl =>
        emit "status=locals_found policy=metadata_and_binder_names_ignored pair_fuel=4096 depth_limit=64 head_fuel=16 name_output_chars=160"
        let compare (mode : String) (applyType heType target : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit := do
          match forallParts 16 applyType with
          | none => emit ("mode=" ++ mode ++ " status=hApply_not_forall_or_metadata_cut head=" ++ head 16 applyType)
          | some (domain, body) =>
            emit ("mode=" ++ mode ++ " comparison=proof_argument " ++ firstDiff 4096 [("root", 0, domain, heType)])
            let conclusion := body.instantiate1 (Lean.mkFVar heDecl.fvarId)
            emit ("mode=" ++ mode ++ " comparison=conclusion " ++ firstDiff 4096 [("root", 0, conclusion, target)])
        compare "raw" hApplyDecl.type heDecl.type goal.type
        compare "snapshot" (Lean.instantiateMVarsCore mctx hApplyDecl.type).1
          (Lean.instantiateMVarsCore mctx heDecl.type).1
          (Lean.instantiateMVarsCore mctx goal.type).1
      | none, _ => emit "status=hApply_local_missing"
      | _, none => emit "status=he_local_missing"

variable {k : Type} [Field k]

variable {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
  {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
  (A : ImageParabolics D J n M ell)

local notation "Gprod" => (∏ᶜ fun _ : J => D.G)
local notation "Uprod" => (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
local notation "iOriginal" =>
  (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))
local notation "iModel" =>
  (inclusion k J A.P (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) A.iU ≫
    inclusion k J (fun _ => D.G) A.P A.iP)

variable {V : Grp (Over (Spec (CommRingCat.of k)))} (j : V ⟶ (∏ᶜ fun _ : J => D.G))
  (Q : QuotientData k (∏ᶜ fun _ : J => D.G) (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))) (R : QuotientData k (∏ᶜ fun _ : J => D.G) V j)
  (P : QuotientData k (∏ᶜ fun _ : J => D.G) (pullback (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j) (pullback.fst (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j ≫ (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))))
  (F : End (∏ᶜ fun _ : J => D.G)) (u : (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) ⟶ V) (hu : (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) ≫ F = u ≫ j)


variable
  (hft : LocallyOfFiniteType (Over.hom (locus k Q R F u hu (orbit k (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j Q R P))))
  (hqc : QuasiCompact (Over.hom (locus k Q R F u hu (orbit k (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j Q R P))))
  (hd : IsClosedImmersion (pullback.diagonal
    (Over.hom (locus k Q R F u hu (orbit k (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j Q R P)))))

private def originalGeometry : Geometry k where
  obj := locus k Q R F u hu (orbit k iOriginal j Q R P)
  locallyOfFiniteType := hft
  quasiCompact := hqc
  closedDiagonal := hd

private def productGeometry : Geometry k where
  obj := modelLocus A j Q R P F u hu
  locallyOfFiniteType := (regularity A j Q R P F u hu hft hqc hd).1
  quasiCompact := (regularity A j Q R P F u hu hft hqc hd).2.1
  closedDiagonal := (regularity A j Q R P F u hu hft hqc hd).2.2

variable {N L : Type} [Group N] [Group L]
  (a : N →* (base k ⟶ ((∏ᶜ fun _ : J => D.G)).X)) (b : L →* (base k ⟶ ((∏ᶜ fun _ : J => D.G)).X))
  (s : L → Aut (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))) (t : L → Aut V)
  (hs : ∀ m, Normalizes k (i := (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))) (b m) (s m).hom)
  (ht : ∀ m, Normalizes k (i := j) (b m) (t m).hom)
  (haF : ∀ n, a n ≫ F.hom.hom = a n) (hbF : ∀ m, b m ≫ F.hom.hom = b m)

include hs in
private theorem productNormalizes (m : L) :
    Normalizes k (i := iModel) (b m) (s m).hom := by
  simpa only [product_radical_factor A] using hs m

private def originalAction : (N × L) →* Aut
    (locus k Q R F u hu (orbit k iOriginal j Q R P)) :=
  HomogeneousLangTranslationActionR8.action k iOriginal j Q R P
    (orbit k iOriginal j Q R P)
    (HomogeneousQuotientIntersectionMapR8.orbit_square k iOriginal j Q R P)
    F u hu a b s t hs ht haF hbF

private def productAction : (N × L) →* Aut (modelLocus A j Q R P F u hu) :=
  HomogeneousLangTranslationActionR8.action k iModel j (radicalQuotient A Q) R
    (intersectionQuotient A j P)
    (orbit k iModel j (radicalQuotient A Q) R (intersectionQuotient A j P))
    (HomogeneousQuotientIntersectionMapR8.orbit_square k iModel j
      (radicalQuotient A Q) R (intersectionQuotient A j P))
    F u ((congrArg (fun i => i ≫ F) (product_radical_factor A)).trans hu)
    a b s t (productNormalizes A b s hs) ht haF hbF

private theorem conjugates_of_square {C0 : Type*} [Category C0] {X Y : C0}
    (e : X ≅ Y) (a0 : Aut X) (b0 : Aut Y)
    (h : a0.hom ≫ e.hom = e.hom ≫ b0.hom) :
    (Aut.autMulEquivOfIso e) a0 = b0 := by
  apply Aut.ext
  change e.inv ≫ a0.hom ≫ e.hom = b0.hom
  rw [h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- The fixed published compact-support Euler functions agree under the
derived SAME-locus action isomorphism. No trace equality is an input. -/
theorem euler_trace [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (qell : CoefficientPrime p) :
    eulerTrace C (productGeometry A j Q R P F u hu hft hqc hd) qell
        (productAction A j Q R P F u hu a b s t hs ht haF hbF) =
      eulerTrace C (originalGeometry j Q R P F u hu hft hqc hd) qell
        (originalAction j Q R P F u hu a b s t hs ht haF hbF) := by
  letI : MulOne (N × L) :=
    (inferInstance : Group (N × L)).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne
  let aTrace : (N × L) →* Aut (productGeometry A j Q R P F u hu hft hqc hd).obj :=
    productAction A j Q R P F u hu a b s t hs ht haF hbF
  let bTrace : (N × L) →* Aut (originalGeometry j Q R P F u hu hft hqc hd).obj :=
    originalAction j Q R P F u hu a b s t hs ht haF hbF
  change eulerTrace C (productGeometry A j Q R P F u hu hft hqc hd) qell aTrace =
    eulerTrace C (originalGeometry j Q R P F u hu hft hqc hd) qell bTrace
  let e := EvenDOriginalProductLocusR58.locusIso A j Q R P F u hu
  have he : ∀ x, (Aut.autMulEquivOfIso
      (X := (productGeometry A j Q R P F u hu hft hqc hd).obj)
      (Y := (originalGeometry j Q R P F u hu hft hqc hd).obj) e)
      (aTrace x) = bTrace x := by
    intro x
    apply conjugates_of_square e
    exact EvenDOriginalProductLocusR58.locusIso_action A j Q R P F u hu
      a b s t hs ht haF hbF x
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_PRODUCT_TRACE_STAGE 00_BEFORE_HELPER_SPECIALIZATION"
      (← IO.getStderr).flush
  have hApply := eulerTrace_same_group (k0 := k) (p0 := p) (K0 := N × L) hp C hSupport hIso
    (productGeometry A j Q R P F u hu hft hqc hd)
    (originalGeometry j Q R P F u hu hft hqc hd) qell e aTrace bTrace
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_PRODUCT_TRACE_STAGE 10_AFTER_HELPER_SPECIALIZATION"
      (← IO.getStderr).flush
  run_tac observeTraceApplication
  refine hApply ?_
  intro x
  apply conjugates_of_square e
  exact EvenDOriginalProductLocusR58.locusIso_action A j Q R P F u hu
    a b s t hs ht haF hbF x
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_PRODUCT_TRACE_STAGE 20_AFTER_FINAL_EXACT"
      (← IO.getStderr).flush

/-- The identical lower cardinal, sum and character are retained. Actual
coordinate reindexing may subsequently use the existing finite equivalence API. -/
theorem contraction [Finite N] [Finite L] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (qell : CoefficientPrime p) (beta : L → ℂ) (n0 : N) :
    FiniteBimoduleContractionR8.contract
        (eulerTrace C (productGeometry A j Q R P F u hu hft hqc hd) qell
          (productAction A j Q R P F u hu a b s t hs ht haF hbF)) beta n0 =
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (originalGeometry j Q R P F u hu hft hqc hd) qell
          (originalAction j Q R P F u hu a b s t hs ht haF hbF)) beta n0 := by
  exact congrArg (fun tr : N × L → ℂ => FiniteBimoduleContractionR8.contract tr beta n0)
    (euler_trace A j Q R P F u hu hft hqc hd a b s t hs ht haF hbF hp C hSupport hIso qell)

end Feit.EvenDOriginalProductTraceR58
