import Feit.EvenDOriginalBDRNormalTraceR57
import Feit.OriginalBDRDesignatedSourceR57

/-! The two SAME raw loci in the designated original BDR comparison.
Both normal actions and their identifications with the prescribed Y actions
come from the same-Q construction. The second trace is transported by the
actual common ambient/Levi fixed-point maps. The literal rational series and
actual dimensions determine the contraction and sign. No trace equality or
isomorphism is an extra premise. The published designated clause, its precise
original root/Frobenius/dual interpretation and registration remain explicit;
this file does not assert an inhabitant or populate the original model. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Feit.EvenDOriginalBDRContractionR58
open GeneralReductiveDLSourceR57 OriginalBDRActualTorusDataR57
open OriginalBDRDesignatedSourceR57 EvenDOriginalBDRNormalTraceR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeFixedPointActionR8 HomogeneousLangFiberR8
open HomogeneousQuotientTranslationsR8 ClassicalCompactSupportInterfaceR8
open EvenDNormalSeriesProjectionR57 FiniteBimoduleContractionR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

/- Diagnostic syntax scan only. No type inference, reduction, synthesis, assignment,
or goal-list mutation. A sorry's raw type argument may include its label binder. -/
private def observeBDRTarget (stage : String) : Lean.Elab.Tactic.TacticM Unit := do
  let mctx ← Lean.getMCtx
  let goals ← Lean.Elab.Tactic.getGoals
  match goals.find? (fun g => !mctx.eAssignment.contains g) with
  | none => Lean.logInfo m!"BDR_SCAN {stage} noUnassignedGoal=true"
  | some goal =>
    match mctx.findDecl? goal with
    | none => Lean.logInfo m!"BDR_SCAN {stage} missingGoalDeclaration=true"
    | some goalDecl =>
      let lctx := goalDecl.lctx
      let head := fun (e : Lean.Expr) =>
        match e.getAppFn with
        | .const n _ => n.toString
        | .fvar id => s!"fvar:{id.name}"
        | .mvar id => s!"mvar:{id.name}"
        | x => x.ctorName
      let rec scan (fuel : Nat) (todo : List (String × Nat × Lean.Expr))
          (cut : Bool) : Option (String × Nat × Lean.Expr) × Bool :=
        match fuel with
        | 0 => (none, cut || !todo.isEmpty)
        | fuel + 1 =>
          match todo with
          | [] => (none, cut)
          | (path, depth, e) :: rest =>
            if e.isSyntheticSorry then (some (path, depth, e), cut)
            else if depth ≥ 64 then scan fuel rest true
            else
              let children := match e with
                | .app f a => [(path ++ ".fn", depth+1, f), (path ++ ".arg", depth+1, a)]
                | .lam _ t b _ => [(path ++ ".lamType", depth+1, t), (path ++ ".lamBody", depth+1, b)]
                | .forallE _ t b _ => [(path ++ ".forallType", depth+1, t), (path ++ ".forallBody", depth+1, b)]
                | .letE _ t v b _ => [(path ++ ".letType", depth+1, t), (path ++ ".letValue", depth+1, v), (path ++ ".letBody", depth+1, b)]
                | .mdata _ b => [(path ++ ".mdata", depth+1, b)]
                | .proj _ _ b => [(path ++ ".proj", depth+1, b)]
                | _ => []
              scan fuel (children ++ rest) cut
      let report := fun (name : String) (e : Lean.Expr) => do
        let (found, cut) := scan 8192 [("$", 0, e)] false
        Lean.logInfo m!"BDR_SCAN {stage} {name} root={e.ctorName} head={head e} synthetic={e.hasSyntheticSorry} mvar={e.hasMVar} looseBVar={e.hasLooseBVars} traversalCut={cut}"
        match found with
        | none => Lean.logInfo m!"BDR_SCAN_PATH {stage} {name} found=false"
        | some (path, depth, sorryExpr) =>
          let rawType := sorryExpr.getArg! 0
          let rawBodyHead := match rawType with
            | .forallE _ _ b _ => head b
            | _ => "notForall"
          Lean.logInfo m!"BDR_SCAN_PATH {stage} {name} found=true path={path} depth={depth} head={head sorryExpr} nargs={sorryExpr.getAppNumArgs} rawTypeCtor={rawType.ctorName} rawTypeHead={head rawType} rawForallBodyHead={rawBodyHead} rawTypeMVar={rawType.hasMVar} rawTypeLooseBVar={rawType.hasLooseBVars}"
          match Lean.Meta.isLabeledSorry? sorryExpr with
          | none => Lean.logInfo m!"BDR_SCAN_LABEL {stage} {name} present=false"
          | some label =>
            match label.module? with
            | none => Lean.logInfo m!"BDR_SCAN_LABEL {stage} {name} present=true location=false"
            | some loc => Lean.logInfo m!"BDR_SCAN_LABEL {stage} {name} module={loc.module} start={loc.range.pos.line}:{loc.range.pos.column} end={loc.range.endPos.line}:{loc.range.endPos.column}"
      let both := fun (name : String) (e : Lean.Expr) => do
        report (name ++ ".raw") e
        report (name ++ ".snapshot") (Lean.instantiateMVarsCore mctx e).1
      Lean.logInfo m!"BDR_SCAN {stage} goal={goal.name} delayed={mctx.dAssignment.contains goal}"
      both "target" goalDecl.type
      let names := if stage == "initial" then
          ["hft₀", "hqc₀", "hd₀", "hft₁", "hqc₁", "hd₁"] else ["h₀"]
      for name in names do
        match lctx.findFromUserName? (Lean.Name.mkSimple name) with
        | none => Lean.logInfo m!"BDR_SCAN_LOCAL {stage} {name} missing=true"
        | some decl =>
          Lean.logInfo m!"BDR_SCAN_LOCAL {stage} {name} fvar={decl.fvarId.name} userName={decl.userName}"
          both (name ++ ".type") decl.type
          if stage != "initial" then
            match decl.value? (allowNondep := true) with
            | none => Lean.logInfo m!"BDR_SCAN_LOCAL {stage} {name} valueAvailable=false"
            | some value => both (name ++ ".value") value

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  [IsAlgClosed K] [Algebra.IsAlgebraic F K]
  (D₀ D₁ D₀star D₁star : Model F K)
  (Q₀ : QuotientData K D₀.G D₀.U (D₀.iU ≫ D₀.iP))
  (R₀ : QuotientData K D₀.G D₀.J D₀.j)
  (P₀ : QuotientData K D₀.G (pullback (D₀.iU ≫ D₀.iP) D₀.j)
    (pullback.fst (D₀.iU ≫ D₀.iP) D₀.j ≫ (D₀.iU ≫ D₀.iP)))
  (Q₁ : QuotientData K D₁.G D₁.U (D₁.iU ≫ D₁.iP))
  (R₁ : QuotientData K D₁.G D₁.J D₁.j)
  (P₁ : QuotientData K D₁.G (pullback (D₁.iU ≫ D₁.iP) D₁.j)
    (pullback.fst (D₁.iU ≫ D₁.iP) D₁.j ≫ (D₁.iU ≫ D₁.iP)))
  (cU₀ : fixedPoints K D₀.sigmaM → Aut D₀.U)
  (cJ₀ : fixedPoints K D₀.sigmaM → Aut D₀.J)
  (hcU₀ : ∀ m, Normalizes K (i := D₀.iU ≫ D₀.iP) (lowerPoint D₀ m) (cU₀ m).hom)
  (hcJ₀ : ∀ m, Normalizes K (i := D₀.j) (lowerPoint D₀ m) (cJ₀ m).hom)
  (cU₁ : fixedPoints K D₁.sigmaM → Aut D₁.U)
  (cJ₁ : fixedPoints K D₁.sigmaM → Aut D₁.J)
  (hcU₁ : ∀ m, Normalizes K (i := D₁.iU ≫ D₁.iP) (lowerPoint D₁ m) (cU₁ m).hom)
  (hcJ₁ : ∀ m, Normalizes K (i := D₁.j) (lowerPoint D₁ m) (cJ₁ m).hom)

local notation "O₀" => HomogeneousQuotientIntersectionMapR8.orbit K
  (D₀.iU ≫ D₀.iP) D₀.j Q₀ R₀ P₀
local notation "O₁" => HomogeneousQuotientIntersectionMapR8.orbit K
  (D₁.iU ≫ D₁.iP) D₁.j Q₁ R₁ P₁
local notation "X₀" => locus K Q₀ R₀ D₀.sigma D₀.step D₀.imageFactorization.symm O₀
local notation "X₁" => locus K Q₁ R₁ D₁.sigma D₁.step D₁.imageFactorization.symm O₁

variable (hft₀ : LocallyOfFiniteType (CategoryTheory.Over.hom
    (HomogeneousLangFiberR8.locus K Q₀ R₀ D₀.sigma D₀.step D₀.imageFactorization.symm
      (HomogeneousQuotientIntersectionMapR8.orbit K
        (D₀.iU ≫ D₀.iP) D₀.j Q₀ R₀ P₀)))) (hqc₀ : QuasiCompact (CategoryTheory.Over.hom
    (HomogeneousLangFiberR8.locus K Q₀ R₀ D₀.sigma D₀.step D₀.imageFactorization.symm
      (HomogeneousQuotientIntersectionMapR8.orbit K
        (D₀.iU ≫ D₀.iP) D₀.j Q₀ R₀ P₀))))
  (hd₀ : IsClosedImmersion (pullback.diagonal (CategoryTheory.Over.hom
    (HomogeneousLangFiberR8.locus K Q₀ R₀ D₀.sigma D₀.step D₀.imageFactorization.symm
      (HomogeneousQuotientIntersectionMapR8.orbit K
        (D₀.iU ≫ D₀.iP) D₀.j Q₀ R₀ P₀)))))
  (hft₁ : LocallyOfFiniteType (CategoryTheory.Over.hom
    (HomogeneousLangFiberR8.locus K Q₁ R₁ D₁.sigma D₁.step D₁.imageFactorization.symm
      (HomogeneousQuotientIntersectionMapR8.orbit K
        (D₁.iU ≫ D₁.iP) D₁.j Q₁ R₁ P₁)))) (hqc₁ : QuasiCompact (CategoryTheory.Over.hom
    (HomogeneousLangFiberR8.locus K Q₁ R₁ D₁.sigma D₁.step D₁.imageFactorization.symm
      (HomogeneousQuotientIntersectionMapR8.orbit K
        (D₁.iU ≫ D₁.iP) D₁.j Q₁ R₁ P₁))))
  (hd₁ : IsClosedImmersion (pullback.diagonal (CategoryTheory.Over.hom
    (HomogeneousLangFiberR8.locus K Q₁ R₁ D₁.sigma D₁.step D₁.imageFactorization.symm
      (HomogeneousQuotientIntersectionMapR8.orbit K
        (D₁.iU ≫ D₁.iP) D₁.j Q₁ R₁ P₁)))))

include hft₀ hqc₀ hd₀ hft₁ hqc₁ hd₁

set_option trace.Elab.definition.header true
set_option trace.Elab.definition.value true
set_option trace.Elab.definition.scc true

/-- The prescribed beta contraction on the SAME two raw product loci.
The finite right-series calculation uses inverse beta values and no degree
factor or inverse-stability assumption. -/
theorem raw_normal_contraction
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S)
    {p : ℕ} [CharP K p] (hp : p.Prime) (C : PublishedCompactSupport K p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : OrdinaryInput S C)
    [IsCommMonObj (Gm K).X] (c : UnitCoordinates K)
    (j : RootsOfUnityIdentification K p)
    (T₀ T₀star : Grp (Over (Spec (CommRingCat.of K))))
    [IsCommMonObj T₀.X] [IsCommMonObj T₀star.X]
    (i₀ : T₀ ⟶ D₀.M) (i₀star : T₀star ⟶ D₀star.M)
    (I J : Type) [Finite I] [Finite J]
    (D : CommonDualDictionary D₀ D₁ D₀star D₁star c T₀ T₀star i₀ i₀star I J p)
    (s : fixedPoints K D₀star.sigmaM)
    (hsemisimple : PrimeToPSemisimple p s)
    (hcentralizer : FullCentralizerInLevi D₀star s)
    (hBDR : NormalComparisonInput S C c j D₀ D₁ D₀star D₁star
      T₀ T₀star i₀ i₀star I J D s Q₀ Q₁)
    (ell : CoefficientPrime p) (d₀ d₁ : ℕ)
    (hdim₀ : topologicalKrullDim (S.variety D₀ Q₀).obj.left = (d₀ : WithBot ℕ∞))
    (hdim₁ : topologicalKrullDim (S.variety D₁ Q₁).obj.left = (d₁ : WithBot ℕ∞))
    (beta : Irr (fixedPoints K D₀.sigmaM))
    (hbeta : rationalSeries S c p j D.roots.delta D.tori s beta) :
    contract
      (eulerTrace C (modelGeometry D₀ Q₀ R₀ P₀ hft₀ hqc₀ hd₀) ell
        (modelAction D₀ Q₀ R₀ P₀ cU₀ cJ₀ hcU₀ hcJ₀)) (beta : _ → ℂ) =
      fun n => (-1 : ℂ)^(d₀+d₁) * contract
        (fun x => eulerTrace C (modelGeometry D₁ Q₁ R₁ P₁ hft₁ hqc₁ hd₁) ell
          (modelAction D₁ Q₁ R₁ P₁ cU₁ cJ₁ hcU₁ hcJ₁)
          (D.primal.upperFixed.symm x.1, D.primal.lowerFixed.symm x.2))
        (beta : _ → ℂ) n := by
  classical
  trace "BDR_BOUNDARY 00 classical"
  run_tac observeBDRTarget "initial"
  have h₀ :
      eulerTrace C (modelGeometry D₀ Q₀ R₀ P₀ hft₀ hqc₀ hd₀) ell
        (modelAction D₀ Q₀ R₀ P₀ cU₀ cJ₀ hcU₀ hcJ₀) =
      eulerTrace C (S.variety D₀ Q₀) ell (S.action D₀ Q₀) :=
    EvenDOriginalBDRNormalTraceR57.model_normal_trace (F := F) (K := K)
      D₀ Q₀ R₀ P₀ cU₀ cJ₀ hcU₀ hcJ₀
      hBackground hDescent hOrbit S hSource hft₀ hqc₀ hd₀ hp C hSupport hIso ell
  trace "BDR_BOUNDARY 10 first trace"
  run_tac observeBDRTarget "after_h0"
  have h₁ :
      eulerTrace C (modelGeometry D₁ Q₁ R₁ P₁ hft₁ hqc₁ hd₁) ell
        (modelAction D₁ Q₁ R₁ P₁ cU₁ cJ₁ hcU₁ hcJ₁) =
      eulerTrace C (S.variety D₁ Q₁) ell (S.action D₁ Q₁) :=
    EvenDOriginalBDRNormalTraceR57.model_normal_trace (F := F) (K := K)
      D₁ Q₁ R₁ P₁ cU₁ cJ₁ hcU₁ hcJ₁
      hBackground hDescent hOrbit S hSource hft₁ hqc₁ hd₁ hp C hSupport hIso ell
  trace "BDR_BOUNDARY 20 second trace"
  let E := seriesFinset S c p j D₀ D₁ D₀star D₁star T₀ T₀star i₀ i₀star I J D s
  have hmem : beta ∈ E := by
    letI : Fintype (Irr (fixedPoints K D₀.sigmaM)) := Fintype.ofFinite _
    letI : DecidablePred (rationalSeries S c p j D.roots.delta D.tori s) :=
      fun b => Classical.propDecidable (rationalSeries S c p j D.roots.delta D.tori s b)
    dsimp only [E, seriesFinset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ beta, hbeta⟩
  trace "BDR_BOUNDARY 30 membership"
  have hprojected := hBDR inferInstance inferInstance hp inferInstance
    hSource hOrdinary hsemisimple hcentralizer ell d₀ d₁ hdim₀ hdim₁
  trace "BDR_BOUNDARY 40 projected"
  have hsecond :
      (fun x => eulerTrace C (modelGeometry D₁ Q₁ R₁ P₁ hft₁ hqc₁ hd₁) ell
        (modelAction D₁ Q₁ R₁ P₁ cU₁ cJ₁ hcU₁ hcJ₁)
        (D.primal.upperFixed.symm x.1, D.primal.lowerFixed.symm x.2)) =
      secondNormalTrace S C D₀ D₁ D.primal Q₁ ell := by
    funext x
    exact congrFun h₁ (D.primal.upperFixed.symm x.1, D.primal.lowerFixed.symm x.2)
  trace "BDR_BOUNDARY 50 second identification"
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let lctx ← Lean.getLCtx
      let mctx ← Lean.getMCtx
      for name in ["h₀", "h₁", "hmem", "hprojected", "hsecond"] do
        match lctx.findFromUserName? (Lean.Name.mkSimple name) with
        | none => Lean.logInfo m!"BDR_LOCAL {name} missing=true"
        | some decl =>
          let type := (Lean.instantiateMVarsCore mctx decl.type).1
          Lean.logInfo m!"BDR_LOCAL {name} typeSynthetic={type.hasSyntheticSorry} typeMVar={type.hasMVar}"
          match decl.value? (allowNondep := true) with
          | none => Lean.logInfo m!"BDR_LOCAL {name} valueAvailable=false"
          | some value =>
            let value := (Lean.instantiateMVarsCore mctx value).1
            Lean.logInfo m!"BDR_LOCAL {name} valueAvailable=true valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar}"
  rw [h₀,hsecond]
  trace "BDR_BOUNDARY 60 rewrites"
  exact contraction_of_projected_equality E
    (eulerTrace C (S.variety D₀ Q₀) ell (S.action D₀ Q₀))
    (secondNormalTrace S C D₀ D₁ D.primal Q₁ ell)
    ((-1 : ℂ)^(d₀+d₁)) hprojected beta hmem
  trace "BDR_BOUNDARY 70 final exact"

end Feit.EvenDOriginalBDRContractionR58

#check Feit.EvenDOriginalBDRContractionR58.raw_normal_contraction
