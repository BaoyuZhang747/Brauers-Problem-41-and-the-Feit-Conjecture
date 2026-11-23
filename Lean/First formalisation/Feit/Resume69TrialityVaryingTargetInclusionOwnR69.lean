import Feit.AxiomGate
import Feit.TrialityVaryingTargetInclusionR69

/-! Fresh full contracts for the coordinate-free target adapter.
The expected propositions are independently elaborated literal expressions.
Positive VALUE occurrence is neither computational relevance nor an
all-argument certificate. Actual output and original attachment remain separate. -/
noncomputable section
open Lean Meta Elab Command
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
set_option pp.proofs true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Feit
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GeneralReductiveDLSourceR57 EvenDTrialityVaryingImagesR55
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 EvenDOriginalProductModelsR58

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

namespace Resume69TrialityVaryingTargetInclusionOwn

def expectedInclusion : Prop :=
∀
    (k F : Type) [Field k] [Field F] [Fintype F] [Algebra F k]
    (D : Data k) (r : ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (FG : End D.G) (FM : End M)
    (hpowerG : D.psi ^ (r+1) = FG) (hpowerM : psiM ^ (r+1) = FM)
    [Finite (fixedPoints k FG)] [Finite (fixedPoints k FM)]
    (A : ImageParabolics D (Fin (r+1)) (fun a => a.val) M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r+1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r+1) => M))
    (hComplete : CompleteQuotient (parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A.P (fun a : Fin (r+1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k (∏ᶜ fun _ : Fin (r+1) => D.G)
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi))),
    (EvenDOriginalProductModelsR58.varyingProductModel
      D r M ell psiM hrestrict FG FM hpowerG hpowerM A hQuotient
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive).j =
    (inclusion k (Fin (r+1)) (fun _ => D.G)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
        (image D (r+1)).j))

def expectedNormalization : Prop :=
∀
    (k F : Type) [Field k] [Field F] [Fintype F] [Algebra F k]
    (D : Data k) (r : ℕ)
    (M : Grp (Over (Spec (CommRingCat.of k)))) (ell : M ⟶ D.G)
    (psiM : End M) (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (FG : End D.G) (FM : End M)
    (hpowerG : D.psi ^ (r+1) = FG) (hpowerM : psiM ^ (r+1) = FM)
    [Finite (fixedPoints k FG)] [Finite (fixedPoints k FM)]
    (A : ImageParabolics D (Fin (r+1)) (fun a => a.val) M ell)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r+1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r+1) => M))
    (hComplete : CompleteQuotient (parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (inclusion k (Fin (r+1)) A.P (fun a : Fin (r+1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain F k (∏ᶜ fun _ : Fin (r+1) => D.G)
      (groupMap k (Fin (r+1)) (fun _ => D.G) (fun _ => D.G)
        (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)))
    (b : base k ⟶ (∏ᶜ fun _ : Fin (r+1) => D.G).X)
    (c : (∏ᶜ targetGroup k r (fun a : Fin (r+1) => (image D a.val).J)
      (image D (r+1)).J) ⟶ (∏ᶜ targetGroup k r (fun a : Fin (r+1) => (image D a.val).J)
      (image D (r+1)).J)),
    HomogeneousQuotientTranslationsR8.Normalizes k (i := (inclusion k (Fin (r+1)) (fun _ => D.G)
      (targetGroup k r (fun a : Fin (r+1) => (image D a.val).J) (image D (r+1)).J)
      (targetInclusion k r D.G (fun a : Fin (r+1) => (image D a.val).J)
        (image D (r+1)).J (fun a : Fin (r+1) => (image D a.val).j)
        (image D (r+1)).j))) b c ↔
    HomogeneousQuotientTranslationsR8.Normalizes k (i := (EvenDOriginalProductModelsR58.varyingProductModel
      D r M ell psiM hrestrict FG FM hpowerG hpowerM A hQuotient
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive).j) b c

-- Both carriers and all geometry are independently spelled above.
run_cmd do
  liftTermElabM do
    for (target, contract) in #[
        (`Feit.TrialityVaryingTargetInclusionR69.target_inclusion_eq, ``expectedInclusion),
        (`Feit.TrialityVaryingTargetInclusionR69.normalizes_target_iff, ``expectedNormalization)] do
      let .thmInfo actual ← getConstInfo target | throwError "Expected ordinary theorem {target}"
      let .defnInfo expected ← getConstInfo contract | throwError "Missing independent contract"
      unless actual.levelParams.isEmpty && expected.levelParams.isEmpty do
        throwError "Unexpected universe generality: exact Type0 geometric telescope required"
      for e in #[actual.type,actual.value,expected.value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean closed contract or actual value"
      Meta.check expected.value
      unless (← isProp expected.value) do throwError "Independent contract is not Prop"
      unless (← isDefEq actual.type expected.value) do throwError "Complete geometric TYPE differs"
      for e in #[actual.type,expected.value] do
        let e ← instantiateMVars e
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison expression"
      logInfo m!"FEIT_EXACT_TYPE {target} expected={contract} actualLevels={actual.levelParams} fullContract=true"

-- Complete TYPE/VALUE and nonreducing domain/result output for both exports.
run_cmd do
  liftTermElabM do
    for (target, expectedCount) in #[
        (`Feit.TrialityVaryingTargetInclusionR69.target_inclusion_eq, 26),
        (`Feit.TrialityVaryingTargetInclusionR69.normalizes_target_iff, 28)] do
      let .thmInfo info ← getConstInfo target | throwError "Expected ordinary theorem"
      for e in #[info.type,info.value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Bad selected TYPE/VALUE"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={info.value.hasSorry} valueSynthetic={info.value.hasSyntheticSorry} valueMVar={info.value.hasMVar} valueFVar={info.value.hasFVar} valueLoose={info.value.hasLooseBVars}"
      for (label,e) in #[("TYPE",info.type),("VALUE",info.value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 150000 then throwError "Selected rendering exceeds150000 characters"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
      let rec visit (fuel : Nat) (e : Expr) (count : Nat) : MetaM Unit := do
        match fuel with
        | 0 => throwError "Geometric telescope exceeded64 visits"
        | fuel+1 =>
          match e with
          | .forallE n domain body bi =>
            if #[`H,`theta,`d,`eN,`eL,`hTrace,`hAction,`hRadical].contains n then
              throwError "Unexpected original-coordinate or outcome input {n}"
            logInfo m!"FEIT_DOMAIN {target} index={count} name={n} binderInfo={repr bi}: {domain}"
            withLocalDecl n bi domain fun x => visit fuel (body.instantiate1 x) (count+1)
          | .mdata _ body => visit fuel body count
          | .letE .. => throwError "Unexpected telescope let"
          | _ =>
            unless count == expectedCount do throwError "Geometric binder count differs"
            logInfo m!"FEIT_COUNTS {target} forall={count} contexts=0"
            logInfo m!"FEIT_RESULT {target}: {e}"
      visit 64 info.type 0

-- A bounded positive search for use of the proved field identity in the transport.
run_cmd do
  let .thmInfo info ← getConstInfo `Feit.TrialityVaryingTargetInclusionR69.normalizes_target_iff
    | throwError "Missing normalization transport"
  let provider := `Feit.TrialityVaryingTargetInclusionR69.target_inclusion_eq
  let mut pending := [info.value]
  let mut visited : Std.HashSet ExprStructEq := {}
  let mut count : Nat := 0
  let mut found := false
  for _ in [:65536] do
    if found then break
    match pending with
    | [] => break
    | e :: rest =>
      pending := rest
      count := count+1
      let key : ExprStructEq := ⟨e⟩
      if visited.contains key then continue
      visited := visited.insert key
      if e.isConstOf provider then found := true
      match e with
      | .app f a => pending := f :: a :: pending
      | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
      | .letE _ t v b _ => pending := v :: b :: t :: pending
      | .mdata _ b | .proj _ _ b => pending := b :: pending
      | _ => pure ()
  unless found do throwError "Proved target field identity not observed in raw VALUE"
  logInfo m!"FEIT_POSITIVE_PROVIDER {provider} rawPops={count} pending={pending.length} cap=65536 duplicatePopsCharged=true positiveOnly=true"

-- Unfiltered actual owned inventory; generated values are checked, not silently omitted.
run_cmd do
  let env ← getEnv
  let moduleName := `Feit.TrialityVaryingTargetInclusionR69
  let some idx := env.getModuleIdx? moduleName | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing owned inventory"
  let mut count : Nat := 0
  for target in data.constNames do
    let info ← getConstInfo target
    unless (match info with | .thmInfo _ | .defnInfo _ => true | _ => false) do
      throwError "Unexpected inventory kind {target}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial inventory declaration"
    let some value := info.value? (allowOpaque := true) | throwError "No stored inventory VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean owned inventory TYPE/VALUE"
    let kind := match info with | .thmInfo _ => "theorem" | _ => "definition"
    logInfo m!"FEIT_INVENTORY {target} kind={kind} tenFlagsFalse=true TYPE={info.type}"
    count := count+1
  unless count >= 2 do throwError "Missing authored declarations"
  logInfo m!"FEIT_INVENTORY_COUNT {count} unselectedGeneratedValues=inventoryOnly"

end Resume69TrialityVaryingTargetInclusionOwn

feit_assert_only_standard_axioms Feit.TrialityVaryingTargetInclusionR69.target_inclusion_eq
feit_assert_only_standard_axioms Feit.TrialityVaryingTargetInclusionR69.normalizes_target_iff
feit_assert_module_axioms Feit.TrialityVaryingTargetInclusionR69
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityVaryingTargetInclusionR69.target_inclusion_eq
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityVaryingTargetInclusionR69.normalizes_target_iff
