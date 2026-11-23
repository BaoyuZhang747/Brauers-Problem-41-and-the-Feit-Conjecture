import Feit.ReeOriginalRadicalOrdinaryR58
import Feit.ReeG4OriginalTorusOrderR57

/-! Attach the derived ordinary comparison to the SAME original Ree raw
consumer. The cyclic normal/lower coordinates and induction operator are
constructed. The uniform signed comparison from the constant geometry to
the varying source remains explicit; it is not supplied by ordinary induction.
No BDR contraction theorem or original-model inhabitant is asserted here. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeG4OriginalRawOrdinaryR58

-- Persistent suggestion metadata: exclude this namespace component from premise indexing.
-- Theorems, proofs and explicit applications remain subject to the ordinary checks.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "ReeG4OriginalRawOrdinaryR58"

open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8
open ExceptionalProperLeviOriginalConclusionR34

/-- Literal normal intersection in the original cyclic carrier, at n=1. -/
def lowerCoordinates {S : Type} [Group S] (psi : MulAut S) (L : Subgroup S)
    (hL : L.map psi.toMonoidHom = L) :
    (normal psi).subgroupOf (CyclicLiftQuotientR14.carrier psi L 1) ≃* L :=
  ((CoprimeMultiplicitySourceGeometryR2.intersectionEquiv
      (normal psi) (CyclicLiftQuotientR14.carrier psi L 1)).trans
    (MulEquiv.subgroupCongr ((inf_comm _ _).trans
      (CyclicLiftQuotientR14.intersection psi L 1 hL
        (Subgroup.normalizer (L : Set S)).one_mem (orderOf psi) rfl
        (map_one psi) (by simpa only [one_pow] using L.one_mem))))).trans
    (CyclicLiftGeometryR14.lowerEquiv psi L).symm

private def transportOperator {X Y X' Y' : Type}
    (eX : X ≃ X') (eY : Y ≃ Y')
    (R : (Y' → cyclotomicClosure) →ₗ[cyclotomicClosure] (X' → cyclotomicClosure)) :
    (Y → cyclotomicClosure) →ₗ[cyclotomicClosure] (X → cyclotomicClosure) where
  toFun f x := R (fun y => f (eY.symm y)) (eX x)
  map_add' f g := by
    funext x
    exact congrFun (R.map_add (fun y => f (eY.symm y)) (fun y => g (eY.symm y))) (eX x)
  map_smul' c f := by
    funext x
    exact congrFun (R.map_smul c (fun y => f (eY.symm y))) (eX x)

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

run_cmd do
  liftM (m := IO) do
    IO.eprintln "REE_RAW_ASSEMBLY_STAGE 00_BEFORE_DECLARATION"
    (← IO.getStderr).flush

/-- Assemble the same raw data and uniform signed comparison over an abstract
finite carrier. The actual source contraction equality is supplied internally
by source_contraction_ordinary at the unchanged original objects. -/
private theorem assemble_original_raw
    {S : Type} [Group S] [Fintype S]
    (phi : MulAut S) (chi : Irr S) (L : Subgroup S)
    (k : Type) [Field k] :
    let psi := phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
    let N := normal psi
    let H := CyclicLiftQuotientR14.carrier psi L 1
    ∀ (C : PublishedCompactSupport k 2) (X : Geometry k) (ell : CoefficientPrime 2)
      (action : OddDualityFiberGeometryR2.Ambient N H →* Aut X.obj)
      (R : (N.subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
      (series : Set (Irr (N.subgroupOf H))) (sign shift : ℕ)
      (hInt : IntegerTraceInput C)
      (htwo : (Nat.card L).factorization 2 < (Nat.card S).factorization 2)
      (hSigned : ∃! theta : Irr (N.subgroupOf H), theta ∈ series ∧
        ∀ n, normalCharacter psi chi n =
          ((-1 : cyclotomicClosure)^sign * R theta.closureValue n : ℂ))
      (hSeries : ∀ (a : H) (theta : Irr (N.subgroupOf H)), theta ∈ series →
        Irr.domainConjugate (conjugationAction (N.subgroupOf H) a) theta ∈ series)
      (hCovariance : ∀ (a : H) (theta : Irr (N.subgroupOf H)), theta ∈ series → ∀ n : N,
        R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) a) theta).closureValue n =
          R theta.closureValue (conjugationAction N a.val n))
      (hGalois : ∀ theta : Irr (N.subgroupOf H), theta ∈ series →
        ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
          R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
      (sourceTrace : N × N.subgroupOf H → ℂ)
      (hRadical : ∀ theta : Irr (N.subgroupOf H), theta ∈ series →
        FiniteBimoduleContractionR8.contract
          (fun x => eulerTrace C X ell action
            (VirtualDiagonalCentralizer.normalProductInclusion N H x))
          (theta : N.subgroupOf H → ℂ) = fun n => (-1 : ℂ)^shift *
            FiniteBimoduleContractionR8.contract sourceTrace (theta : N.subgroupOf H → ℂ) n)
      (hComparison : ∀ theta : Irr (N.subgroupOf H), theta ∈ series → ∀ n : N,
        FiniteBimoduleContractionR8.contract sourceTrace (theta : N.subgroupOf H → ℂ) n =
          (R theta.closureValue n : ℂ)),
      RawOriginalData phi chi L k 2 := by
  intro psi N H C X ell action R series sign shift hInt htwo
    hSigned hSeries hCovariance hGalois sourceTrace hRadical hComparison
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_ASSEMBLY_STAGE 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  refine ⟨C, X, ell, action, R, series, sign, shift, hInt, htwo,
    hSigned, hSeries, hCovariance, hGalois, ?_⟩
  intro theta htheta
  refine (hRadical theta htheta).trans ?_
  funext n
  refine congrArg (fun z : ℂ => (-1 : ℂ)^shift * z) ?_
  exact hComparison theta htheta n
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_ASSEMBLY_STAGE 70_AFTER_FINITE_ASSEMBLY"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "REE_RAW_ASSEMBLY_STAGE 80_AFTER_DECLARATION"
    (← IO.getStderr).flush

variable {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
  (D : Data k) (F : End D.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (E : ParabolicData (F := F0) D F hQuotient)
  (i : E.M ⟶ D.G) [Mono i.hom.hom]
  (hF : E.sigmaM ≫ i = i ≫ F)
  (h : base k ⟶ D.G.X) (hf : pointEnd k F h = h)
  (wordLength : ℕ) (hpower : D.psi ^ (wordLength + 1) = F)
  [Fintype (fixedPoints k F)]
  (phi : MulAut (fixedPoints k F)) (chi : Irr (fixedPoints k F))

local notation "j" => conjugatedFixedMap k i E.sigmaM F hF h hf
local notation "psi0" =>
  phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
local notation "N0" => normal psi0
local notation "H0" => CyclicLiftQuotientR14.carrier psi0 (MonoidHom.range (j)) 1
local notation "M0" => Subgroup.subgroupOf (N0) (H0)

variable (hL :
  Subgroup.map
    ((phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom)
    (MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf)) =
  MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf))
  (P : PublishedSource (F := F0) (K := k))

/- Diagnostic syntax scan only. No type inference, reduction, synthesis, assignment,
or goal-list mutation. A sorry's raw type argument may include its label binder. -/
private def observeRawTarget (stage : String) : Lean.Elab.Tactic.TacticM Unit := do
  let mctx ← Lean.getMCtx
  let goals ← Lean.Elab.Tactic.getGoals
  match goals.find? (fun g => !mctx.eAssignment.contains g) with
  | none => Lean.logInfo m!"REE_RAW_SCAN {stage} noUnassignedGoal=true"
  | some goal =>
    match mctx.findDecl? goal with
    | none => Lean.logInfo m!"REE_RAW_SCAN {stage} missingGoalDeclaration=true"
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
        Lean.logInfo m!"REE_RAW_SCAN {stage} {name} root={e.ctorName} head={head e} synthetic={e.hasSyntheticSorry} mvar={e.hasMVar} looseBVar={e.hasLooseBVars} traversalCut={cut}"
        match found with
        | none => Lean.logInfo m!"REE_RAW_SCAN_PATH {stage} {name} found=false"
        | some (path, depth, sorryExpr) =>
          let rawType := sorryExpr.getArg! 0
          let rawBodyHead := match rawType with
            | .forallE _ _ b _ => head b
            | _ => "notForall"
          Lean.logInfo m!"REE_RAW_SCAN_PATH {stage} {name} found=true path={path} depth={depth} head={head sorryExpr} nargs={sorryExpr.getAppNumArgs} rawTypeCtor={rawType.ctorName} rawTypeHead={head rawType} rawForallBodyHead={rawBodyHead} rawTypeMVar={rawType.hasMVar} rawTypeLooseBVar={rawType.hasLooseBVars}"
          match Lean.Meta.isLabeledSorry? sorryExpr with
          | none => Lean.logInfo m!"REE_RAW_SCAN_LABEL {stage} {name} present=false"
          | some label =>
            match label.module? with
            | none => Lean.logInfo m!"REE_RAW_SCAN_LABEL {stage} {name} present=true location=false"
            | some loc => Lean.logInfo m!"REE_RAW_SCAN_LABEL {stage} {name} module={loc.module} start={loc.range.pos.line}:{loc.range.pos.column} end={loc.range.endPos.line}:{loc.range.endPos.column}"
      let both := fun (name : String) (e : Lean.Expr) => do
        report (name ++ ".raw") e
        report (name ++ ".snapshot") (Lean.instantiateMVarsCore mctx e).1
      Lean.logInfo m!"REE_RAW_SCAN {stage} goal={goal.name} delayed={mctx.dAssignment.contains goal}"
      both "target" goalDecl.type
      let names := ["D", "F", "hQuotient", "E", "i", "hF", "h", "hf",
        "wordLength", "hpower", "phi", "chi", "hL", "P"]
      for name in names do
        match lctx.findFromUserName? (Lean.Name.mkSimple name) with
        | none => Lean.logInfo m!"REE_RAW_SCAN_LOCAL {stage} {name} missing=true"
        | some decl =>
          Lean.logInfo m!"REE_RAW_SCAN_LOCAL {stage} {name} fvar={decl.fvarId.name} userName={decl.userName}"
          both (name ++ ".type") decl.type
          if stage != "initial" then
            match decl.value? (allowNondep := true) with
            | none => Lean.logInfo m!"REE_RAW_SCAN_LOCAL {stage} {name} valueAvailable=false"
            | some value => both (name ++ ".value") value


/-- The actual published induction on the canonical cyclic normal coordinates. -/
def originalInduction :
    (↥(Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf)) 1)) → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (↥(normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) → cyclotomicClosure) := by
  run_tac observeRawTarget "initial"
  exact
    transportOperator
      (X := ↥(N0)) (Y := ↥(M0))
      (X' := fixedPoints k F) (Y' := fixedPoints k E.sigmaM)
      (normalEquiv psi0).symm.toEquiv
      ((lowerCoordinates psi0 (j).range hL).trans
        (ReeOriginalNormalizedOrdinaryR58.originalLowerEquiv
          D F hQuotient E i hF h hf)).toEquiv
      (P.induction (originalModel (F := F0) (K := k)
        D wordLength F hpower hQuotient E))

run_cmd do
  let env ← Lean.getEnv
  match env.find? `Feit.ReeG4OriginalRawOrdinaryR58.originalInduction (skipRealize := true) with
  | none => Lean.logInfo "REE_RAW_STORED present=false"
  | some info =>
    Lean.logInfo m!"REE_RAW_STORED present=true typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar}"
    match info.value? (allowOpaque := true) with
    | none => Lean.logInfo "REE_RAW_STORED valueAvailable=false"
    | some value =>
      Lean.logInfo m!"REE_RAW_STORED valueAvailable=true valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar}"

variable [IsAlgClosed k] [Algebra.IsAlgebraic F0 k] [CharP k 2]
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)

local notation "V0" => ReeOriginalRadicalOrdinaryR58.originalVarying
  D F hQuotient E i hF h hf wordLength hpower hProduct
local notation "R0" => originalInduction D F hQuotient E i hF h hf
  wordLength hpower phi chi hL P

run_cmd do
  liftM (m := IO) do
    IO.eprintln "REE_RAW_EQUALITY_STAGE 00_BEFORE_DECLARATION"
    (← IO.getStderr).flush

/-- The same source contraction equals the original induction in the fixed cyclic
coordinates. Raw packaging, signed comparison and series premises are not inputs. -/
private theorem source_contraction_ordinary
    (hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h)
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (hSource : ConstructionInput P)
    (C : PublishedCompactSupport k 2) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (hOrdinary : OrdinaryInput P C)
    (ell : CoefficientPrime 2) (theta : Irr M0) (n : N0) :
    FiniteBimoduleContractionR8.contract
      (fun x : N0 × M0 => eulerTrace C
        (TrialityOriginalSkewSourceR50.comparisonData V0).source ell
        (TrialityOriginalSkewSourceR50.comparisonData V0).sourceAction
        ((normalEquiv psi0).symm x.1, lowerCoordinates psi0 (j).range hL x.2))
      (theta : M0 → ℂ) n = (R0 theta.closureValue n : ℂ) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_EQUALITY_STAGE 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  let eM := lowerCoordinates psi0 (j).range hL
  let beta : Irr (j).range := VirtualFiberProduct.pullbackIrr eM.symm theta
  have hb : (theta : M0 → ℂ) = fun m => beta (eM m) := by
    funext m
    simp only [beta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
  refine (congrArg
    (fun f : M0 → ℂ => FiniteBimoduleContractionR8.contract
      (fun x : N0 × M0 => eulerTrace C
        (TrialityOriginalSkewSourceR50.comparisonData V0).source ell
        (TrialityOriginalSkewSourceR50.comparisonData V0).sourceAction
        ((normalEquiv psi0).symm x.1, eM x.2)) f n) hb).trans ?_
  refine (FiniteBimoduleContractionEquivalenceR8.comp_equiv
    (normalEquiv psi0).symm eM
    (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V0).source ell
      (TrialityOriginalSkewSourceR50.comparisonData V0).sourceAction)
    (beta : (j).range → ℂ) n).trans ?_
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_EQUALITY_STAGE 40_AFTER_BETA_CONTRACT_EQUIV"
      (← IO.getStderr).flush
  have htrace : eulerTrace C
      (TrialityOriginalSkewSourceR50.comparisonData V0).source ell
      (TrialityOriginalSkewSourceR50.comparisonData V0).sourceAction =
    eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V0).target ell
      (TrialityOriginalSkewSourceR50.comparisonData V0).targetAction := by
    funext x
    exact CompactSupportEquivariantContextR9.comparison Nat.prime_two C
      hSupport hIso ell (TrialityOriginalSkewSourceR50.comparisonData V0) x
  refine (congrArg
    (fun tr : fixedPoints k F × (j).range → ℂ =>
      FiniteBimoduleContractionR8.contract tr (beta : (j).range → ℂ)
        ((normalEquiv psi0).symm n)) htrace).trans ?_
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_EQUALITY_STAGE 50_AFTER_TRACE_REWRITE"
      (← IO.getStderr).flush
  have hord := (ReeOriginalRadicalOrdinaryR58.ordinary_on_original_range
    D F hQuotient E i hF h hf wordLength hpower hProduct hLevi
    hBackground hDescent hOrbit P hSource Nat.prime_two C hSupport hIso
    hOrdinary ell beta ((normalEquiv psi0).symm n)).2.2
  refine hord.trans ?_
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_EQUALITY_STAGE 60_AFTER_ORDINARY_TRANS"
      (← IO.getStderr).flush
  letI : Finite (fixedPoints k E.sigmaM) := E.finiteLower
  have hvalues :
      (VirtualFiberProduct.pullbackIrr
        (ReeOriginalNormalizedOrdinaryR58.originalLowerEquiv
          D F hQuotient E i hF h hf).symm beta).closureValue =
      fun t => theta.closureValue (eM.symm
        ((ReeOriginalNormalizedOrdinaryR58.originalLowerEquiv
          D F hQuotient E i hF h hf).symm t)) := by
    funext t
    apply Subtype.ext
    simp only [Irr.closureValue_coe, VirtualFiberProduct.pullbackIrr_apply, beta]
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_EQUALITY_STAGE 65_AFTER_VALUES_EQUALITY"
      (← IO.getStderr).flush
  refine (congrArg
    (fun f : fixedPoints k E.sigmaM → cyclotomicClosure =>
      (P.induction (originalModel D wordLength F hpower hQuotient E) f
        ((normalEquiv psi0).symm n) : ℂ)) hvalues).trans ?_
  rfl
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_EQUALITY_STAGE 70_AFTER_VALUES_FINAL_RFL"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "REE_RAW_EQUALITY_STAGE 80_AFTER_DECLARATION"
    (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "REE_RAW_FINAL_STAGE 00_BEFORE_DECLARATION"
    (← IO.getStderr).flush

/-- Fill the original raw consumer with the derived ordinary comparison.
The SAME uniform d is fixed before theta; its source-side radical equation
is still an explicit obligation. Field exponent and word length are distinct. -/
theorem original_raw_data
    (hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h)
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (hSource : ConstructionInput P)
    (C : PublishedCompactSupport k 2) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (hOrdinary : OrdinaryInput P C)
    (X : Geometry k) (ell : CoefficientPrime 2)
    (action : OddDualityFiberGeometryR2.Ambient N0 H0 →* Aut X.obj)
    (series : Set (Irr M0)) (sign shift : ℕ)
    (hInt : IntegerTraceInput C)
    (fieldExponent : ℕ) (hFieldPositive : 0 < fieldExponent)
    (hT : Nat.card (fixedPoints k E.sigmaM) = (2^fieldExponent - 1)^2)
    (hS : Nat.card (fixedPoints k F) =
      (2^fieldExponent)^12 * ((2^fieldExponent)^6 + 1) *
        ((2^fieldExponent)^4 - 1) * ((2^fieldExponent)^3 + 1) *
        (2^fieldExponent - 1))
    (hSigned : ∃! theta : Irr M0, theta ∈ series ∧
      ∀ n, normalCharacter psi0 chi n =
        ((-1 : cyclotomicClosure)^sign * R0 theta.closureValue n : ℂ))
    (hSeries : ∀ (a : H0) (theta : Irr M0), theta ∈ series →
      Irr.domainConjugate (conjugationAction M0 a) theta ∈ series)
    (hCovariance : ∀ (a : H0) (theta : Irr M0), theta ∈ series → ∀ n : N0,
      R0 (Irr.domainConjugate (conjugationAction M0 a) theta).closureValue n =
        R0 theta.closureValue (conjugationAction N0 a.val n))
    (hGalois : ∀ theta : Irr M0, theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N0),
        R0 (fun m => tau (theta.closureValue m)) n = tau (R0 theta.closureValue n))
    (hRadical : ∀ theta : Irr M0, theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell action
          (VirtualDiagonalCentralizer.normalProductInclusion N0 H0 x))
        (theta : M0 → ℂ) = fun n => (-1 : ℂ)^shift *
          FiniteBimoduleContractionR8.contract
            (fun x : N0 × M0 => eulerTrace C
              (TrialityOriginalSkewSourceR50.comparisonData V0).source ell
              (TrialityOriginalSkewSourceR50.comparisonData V0).sourceAction
              ((normalEquiv psi0).symm x.1, lowerCoordinates psi0 (j).range hL x.2))
            (theta : M0 → ℂ) n) :
    RawOriginalData phi chi (j).range k 2 := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_FINAL_STAGE 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  refine assemble_original_raw phi chi (j).range k
    C X ell action R0 series sign shift hInt
    (ReeG4OriginalTorusOrderR57.conjugated_two_part_lt k i E.sigmaM F hF h hf
      fieldExponent hFieldPositive hT hS)
    hSigned hSeries hCovariance hGalois
    (fun x : N0 × M0 => eulerTrace C
      (TrialityOriginalSkewSourceR50.comparisonData V0).source ell
      (TrialityOriginalSkewSourceR50.comparisonData V0).sourceAction
      ((normalEquiv psi0).symm x.1, lowerCoordinates psi0 (j).range hL x.2))
    hRadical ?_
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_FINAL_STAGE 20_AFTER_ASSEMBLY_APPLICATION"
      (← IO.getStderr).flush
  intro theta htheta n
  exact source_contraction_ordinary
    (D := D) (F := F) (hQuotient := hQuotient) (E := E) (i := i)
    (hF := hF) (h := h) (hf := hf) (wordLength := wordLength) (hpower := hpower)
    (phi := phi) (chi := chi) (hL := hL) (P := P) (hProduct := hProduct)
    hLevi hBackground hDescent hOrbit hSource C hSupport hIso hOrdinary ell theta n
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RAW_FINAL_STAGE 80_AFTER_EQUALITY_HELPER"
      (← IO.getStderr).flush

end Feit.ReeG4OriginalRawOrdinaryR58
