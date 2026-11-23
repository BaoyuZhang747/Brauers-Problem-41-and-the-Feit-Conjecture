import Feit.AxiomGate
import Feit.TypeASelectedAmbientFiniteModelPowerR69

/-! Independent full contracts for the all-test zero-weight attachment and
SAME original chosen-data ambient period, plus the private parity helper.
No module theorem TYPE/VALUE is reused to manufacture an expected proposition.
Actual output review retains ordinary display and original application limits. -/
noncomputable section
open Lean Meta Elab Command
open Feit CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6 SpecialLinearWeightBlocksR6
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Resume69SelectedAmbientFiniteModelPowerAudit
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct

attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing

attribute [local instance] TypeASelectedAmbientFiniteModelPowerR69.torusFintype

section ExpectedExpressions
set_option backward.isDefEq.respectTransparency false

def expectedAmbient : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F = p ^ f),
    End.of (SpecialLinearPolynomialSchemeR8.power L I p f) =
      SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I (fun _ => 0)

def expectedGraph : Prop :=
  ∀ (L I : Type) [Field L]
    [Fintype I] [DecidableEq I] (b : Bool) (m : ℕ)
    (hparity : Even ((if b then 1 else 0 : ℕ) * m)),
    (if b then End.of (SpecialLinearPolynomialSchemeR8.graph L I)
      else (1 : End (specialGroup L I (fun _ => 0)))) ^ m = 1

def expectedOriginal : Prop :=
  ∀ (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
  (lam : ScalarLabels L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top («K» :=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)

  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (U : NormalizedLinearSourceCharacterInterfaceR6.LinearSourceMap F L p psi
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L))
  (hE2 : NormalizedLinearSourceCharacterInterfaceR6.LinearPublishedEvaluation F L p psi h hb hJordan
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L) U)
  (rho : Irr (GeneralLinearGroup (Fin n) F)) (hrho : rho=U.character n hn lam)
  (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan)
  (hNat : ClassicalConcreteToralNaturalityR8.ToralColumnNaturalityInput F L p psi V)
  (hSigned : SignedSeriesBijectionInput p psi V)
  (hGalois : DLGaloisCommutationInput p psi V)
  (hCovariance : DLAutomorphismCommutationInput F L p psi V)
  (hPartition : RationalSeriesPartitionInput p psi V)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
  (hEquivariance : SeriesEquivarianceInput p psi V)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi V)
  (hLift : PrimalRelativeNormalizerLiftInput («F» :=F) («L» :=L))
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi V)
  [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hno : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉StandardLinearStabilizerImageR7.image F (Fin n) chi)
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho),
    letI : Fintype F := Fintype.ofFinite F
    let chosen := TypeALinearNoGraphSelectedGeometryR44.chosenData
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
      («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
      («U» := U) («rho» := rho) («f» := f) («chi» := chi)
      («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
      («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
      («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
      («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
      («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
    let m := Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)
    let e := SpecialLinearWeightedGroupBaseChangeR69.groupIso (Fin n) F L (fun _ => 0)
    let BC := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp
    let f0 := SpecialLinearWeightedFrobeniusR69.frobenius F (Fin n) (fun _ => 0)
    0 < m ∧
      (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p
        (f / Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) chosen.b 1)) ^ m =
        e.inv ≫ BC.map (f0 ^ 1) ≫ e.hom

end ExpectedExpressions
end Resume69SelectedAmbientFiniteModelPowerAudit

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.TypeASelectedAmbientFiniteModelPowerR69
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
        (``TypeASelectedAmbientFiniteModelPowerR69.ambient_power_eq_transported,
          ``Resume69SelectedAmbientFiniteModelPowerAudit.expectedAmbient),
        (privateName (moduleName ++ `optional_graph_even),
          ``Resume69SelectedAmbientFiniteModelPowerAudit.expectedGraph),
        (``TypeASelectedAmbientFiniteModelPowerR69.selected_original_ambient_finite_model_power,
          ``Resume69SelectedAmbientFiniteModelPowerAudit.expectedOriginal)] do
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
    let moduleName := `Feit.TypeASelectedAmbientFiniteModelPowerR69
    let privateName := Lean.mkPrivateNameCore moduleName
    let theoremNames := #[
      ``TypeASelectedAmbientFiniteModelPowerR69.ambient_power_eq_transported,
      privateName (moduleName ++ `optional_graph_even),
      ``TypeASelectedAmbientFiniteModelPowerR69.selected_original_ambient_finite_model_power]
    let dictionaryNames := #[``TypeASelectedAmbientFiniteModelPowerR69.torusFintype]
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

feit_assert_module_axioms Feit.TypeASelectedAmbientFiniteModelPowerR69

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.TypeASelectedAmbientFiniteModelPowerR69
    | throwError "Missing exact owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
  unless data.constNames.size ≥ 4 do throwError "Owned inventory has too few declarations"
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
