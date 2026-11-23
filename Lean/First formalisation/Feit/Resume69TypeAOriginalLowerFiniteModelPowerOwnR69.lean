import Feit.AxiomGate
import Feit.TypeAOriginalLowerFiniteModelPowerR69

/-! Independent complete original contracts for the plain lower square and
positive finite-model power. Six private proof contracts are checked as well.
The entire owned inventory is checked without filtering generated declarations.
Stored theorem values are displayed; proof provenance is not a name-search gate.
Actual output review must retain all printing and original application limits. -/
noncomputable section
open Lean Meta Elab Command
open Feit CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearAmbientSchemeR6 SpecialLinearWeightBlocksR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Resume69OriginalLowerFiniteModelPowerAudit
attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing
  TypeAOriginalLowerFiniteModelPowerR69.overFiniteLimits
  TypeAOriginalLowerFiniteModelPowerR69.groupFiniteLimits
  TypeAOriginalLowerFiniteModelPowerR69.torusFintype

section ExpectedExpressions
set_option backward.isDefEq.respectTransparency false

def expectedExt : Prop :=
  ∀ (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)
    (a b : specialGroup K I w ⟶ specialGroup K I (fun _ => 0))
    (hab : ∀ (A : CommAlgCat K)
      (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X),
      ambientPointEquiv K I A (x ≫ a.hom.hom) =
        ambientPointEquiv K I A (x ≫ b.hom.hom)), a = b

def expectedMonoOver : Prop :=
  ∀ (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ),
    Mono (ambientInclusion K I w).hom.hom

def expectedMono : Prop :=
  ∀ (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ),
    Mono (ambientInclusion K I w)

universe uC uD vC vD

def expectedConjugatePower : Prop :=
  ∀ {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    (BC : C ⥤ D) {X : C} {Y : D} (e : BC.obj X ≅ Y) (f0 : End X) (m : ℕ),
    (End.of (e.inv ≫ BC.map f0 ≫ e.hom)) ^ m =
      e.inv ≫ BC.map (f0 ^ m) ≫ e.hom

def expectedTransportPower : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ) (m : ℕ),
    (SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I w) ^ m =
      (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).inv ≫
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp).map
          ((SpecialLinearWeightedFrobeniusR69.frobenius F I w) ^ m) ≫
        (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom

def expectedTransportSquare : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ)
    (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F = p ^ f),
    SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I w ≫
        ambientInclusion L I w =
      ambientInclusion L I w ≫ SpecialLinearPolynomialSchemeR8.power L I p f

def expectedOriginalSquare : Prop :=
  ∀ (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
    (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
    (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
    (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F = p ^ f)
    (w : Index L (scalarFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j,
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i) =
        w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i = w j),
    SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq w hw ≫
        ambientInclusion L (Fin n)
          (w ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) =
      ambientInclusion L (Fin n)
          (w ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) ≫
        SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false
          (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)

def expectedOriginalPower : Prop :=
  ∀ (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
    (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
    (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
    (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F = p ^ f)
    (w : Index L (scalarFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j,
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i) =
        w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i = w j),
    letI : Fintype F := Fintype.ofFinite F
    let M := 2 * orderOf (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    let e := SpecialLinearWeightedGroupBaseChangeR69.groupIso (Fin n) F L
      (w ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm)
    let BC := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp
    let f0 := SpecialLinearWeightedFrobeniusR69.frobenius F (Fin n)
      (w ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm)
    0 < M ∧
      (SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq w hw) ^ M =
        e.inv ≫ BC.map (f0 ^ M) ≫ e.hom

end ExpectedExpressions
end Resume69OriginalLowerFiniteModelPowerAudit

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.TypeAOriginalLowerFiniteModelPowerR69
    let privateName := Lean.mkPrivateNameCore moduleName
    let clean (e : Expr) : MetaM Unit := do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean original contract"
    let rec binderShape (fuel : Nat) (a e : Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Exact binder-shape bound128 exceeded"
      | fuel+1 =>
        match a,e with
        | .mdata _ a,e => binderShape fuel a e
        | a,.mdata _ e => binderShape fuel a e
        | .forallE _ _ ab ai,.forallE _ _ eb ei =>
          unless ai == ei do throwError "Original binder visibility differs"
          binderShape fuel ab eb
        | .letE _ _ _ ab _,.letE _ _ _ eb _ => binderShape fuel ab eb
        | .forallE ..,_ | _,.forallE .. | .letE ..,_ | _,.letE .. =>
          throwError "Original forall/let shape differs"
        | _,_ => pure ()
    for (target,expectedName) in #[
        (privateName (moduleName ++ `weighted_to_ambient_ext),
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedExt),
        (privateName (moduleName ++ `plain_inclusion_mono_over),
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedMonoOver),
        (privateName (moduleName ++ `plain_inclusion_mono),
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedMono),
        (privateName (moduleName ++ `conjugate_map_power),
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedConjugatePower),
        (privateName (moduleName ++ `transported_power),
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedTransportPower),
        (privateName (moduleName ++ `transported_plain_square),
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedTransportSquare),
        (``TypeAOriginalLowerFiniteModelPowerR69.original_lower_plain_square,
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedOriginalSquare),
        (``TypeAOriginalLowerFiniteModelPowerR69.original_lower_finite_model_power,
          ``Resume69OriginalLowerFiniteModelPowerAudit.expectedOriginalPower)] do
      let ai ← getConstInfo target
      let ei ← getConstInfo expectedName
      let .thmInfo _ := ai | throwError "Expected actual theorem"
      let .defnInfo expectedInfo := ei | throwError "Missing independent full contract"
      if ai.isUnsafe || ai.isPartial || ei.isUnsafe || ei.isPartial then
        throwError "Unsafe/partial contract declaration"
      unless ai.levelParams.length == ei.levelParams.length do throwError "Universe arity differs"
      clean ai.type
      clean expectedInfo.value
      let ec ← mkConstWithFreshMVarLevels expectedName
      let expected := expectedInfo.value.instantiateLevelParams ei.levelParams ec.constLevels!
      let actual := ai.type
      Meta.check expected
      unless (← isDefEq (← inferType expected) (mkSort .zero)) do
        throwError "Expected original proposition"
      unless (← isDefEq actual expected) do throwError "Independent complete TYPE differs: {target}"
      let actualLevels := ai.levelParams.map Level.param
      let solved ← ec.constLevels!.mapM instantiateLevelMVars
      unless solved.length == actualLevels.length &&
          solved.all (fun l => actualLevels.contains l) &&
          actualLevels.all (fun l => solved.contains l) do
        throwError "Universe parameters are not a rigid bijection: {target}"
      let checkedExpected ← instantiateMVars expected
      clean checkedExpected
      clean (← instantiateMVars actual)
      binderShape 128 actual checkedExpected
      logInfo m!"FEIT_EXACT_TYPE_PASS {target} expected={expectedName} rigidUniverseBijection=true levels={actualLevels}/{solved}"
      let rendered := (← ppExpr checkedExpected).pretty
      if rendered.length > 65536 then throwError "Expected TYPE display exceeds65536chars"
      logInfo m!"FEIT_EXPECTED_TYPE {target}: {rendered}"
      logInfo m!"FEIT_EXPECTED_DISPLAY {target}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.TypeAOriginalLowerFiniteModelPowerR69
    let privateName := Lean.mkPrivateNameCore moduleName
    let theoremNames := #[
      privateName (moduleName ++ `weighted_to_ambient_ext),
      privateName (moduleName ++ `plain_inclusion_mono_over),
      privateName (moduleName ++ `plain_inclusion_mono),
      privateName (moduleName ++ `conjugate_map_power),
      privateName (moduleName ++ `transported_power),
      privateName (moduleName ++ `transported_plain_square),
      ``TypeAOriginalLowerFiniteModelPowerR69.original_lower_plain_square,
      ``TypeAOriginalLowerFiniteModelPowerR69.original_lower_finite_model_power]
    let dictionaryNames := #[
      ``TypeAOriginalLowerFiniteModelPowerR69.overFiniteLimits,
      ``TypeAOriginalLowerFiniteModelPowerR69.groupFiniteLimits,
      ``TypeAOriginalLowerFiniteModelPowerR69.torusFintype]
    for target in theoremNames ++ dictionaryNames do
      let info ← getConstInfo target
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial selected declaration"
      if theoremNames.contains target then
        unless (match info with | .thmInfo _ => true | _ => false) do
          throwError "Selected theorem kind differs"
      else
        match info with
        | .thmInfo _ | .defnInfo _ => pure ()
        | _ => throwError "Unexpected canonical dictionary kind"
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected expression"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      logInfo m!"FEIT_LEVELS {target}: {info.levelParams}"
      logInfo m!"FEIT_KIND {target}: theorem={info.isTheorem}"
      for (label,e) in #[("TYPE",info.type),("VALUE",value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 65536 then throwError "Selected display exceeds65536chars"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
      let rec visit (fuel : Nat) (ty : Expr) (domains contexts : Nat) : MetaM Unit := do
        match fuel with
        | 0 => throwError "Selected telescope bound128 exceeded"
        | fuel+1 =>
          match ty with
          | .mdata _ b => visit fuel b domains contexts
          | .forallE n t b bi =>
            logInfo m!"FEIT_DOMAIN {target} {domains} {n} {reprStr bi}: {t}"
            withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (domains+1) contexts
          | .letE n t v b nondep =>
            logInfo m!"FEIT_CONTEXT {target} {contexts} {n}: {t} := {v}"
            withLetDecl n t v (nondep := nondep) fun x =>
              visit fuel (b.instantiate1 x) domains (contexts+1)
          | _ => logInfo m!"FEIT_RESULT {target} domains={domains} contexts={contexts}: {ty}"
      visit 128 info.type 0 0

feit_assert_module_axioms Feit.TypeAOriginalLowerFiniteModelPowerR69

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.TypeAOriginalLowerFiniteModelPowerR69
    | throwError "Missing exact owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
  unless data.constNames.size ≥ 11 do throwError "Owned inventory has too few declarations"
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inventory declaration"
    match info with
    | .defnInfo _ | .thmInfo _ => pure ()
    | _ => throwError "Unexpected inventory kind"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory expression"
    logInfo m!"FEIT_INVENTORY {target}: {info.type}"
    logInfo m!"FEIT_INVENTORY_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_INVENTORY_TOTAL {data.constNames.size}"
