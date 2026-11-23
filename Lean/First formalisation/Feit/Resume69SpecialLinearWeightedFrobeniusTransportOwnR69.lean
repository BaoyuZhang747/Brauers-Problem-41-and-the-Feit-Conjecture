import Feit.AxiomGate
import Feit.SpecialLinearWeightedFrobeniusTransportR69

/-! Independently written full contracts for the actual weighted Frobenius
transport and both literal data definitions. All owned declarations remain in
the unfiltered safety/axiom inventory. Bounded printing can omit proof details;
actual output review must preserve those omissions and source fallbacks. -/
noncomputable section
open Lean Meta Elab Command
open Feit CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearWeightBlocksR6 ScalarExtensionPullbackNaturalityR7
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Resume69WeightedFrobeniusTransportAudit
attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing

section ExpectedExpressions
set_option backward.isDefEq.respectTransparency false

def expectedCoordinateMap :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ),
    SpecialRing L I w →ₐ[L] SpecialRing L I w

def expectedSquare : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ),
    let R := SpecialRing F I w
    let E := SpecialLinearWeightedBaseChangeR69.equiv I F L w
    E.toAlgHom.comp (tensorMap F L R R (FiniteField.frobeniusAlgHom F R)) =
      (SpecialLinearWeightedFrobeniusTransportR69.coordinateMap F L I w).comp E.toAlgHom

def expectedRestriction : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ)
    (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]
    (f : SpecialRing L I w →ₐ[L] A),
    let E := SpecialLinearWeightedBaseChangeR69.equiv I F L w
    SpecialLinearWeightedBaseChangeR69.restrict I F L w A
      ((f.comp (SpecialLinearWeightedFrobeniusTransportR69.coordinateMap F L I w)).comp
        E.toAlgHom) =
      (SpecialLinearWeightedBaseChangeR69.restrict I F L w A (f.comp E.toAlgHom)).comp
        (FiniteField.frobeniusAlgHom F (SpecialRing F I w))

def expectedCoordinatePoints : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ)
    (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]
    (f : SpecialRing L I w →ₐ[L] A),
    toSpecial L I w
      (f.comp (SpecialLinearWeightedFrobeniusTransportR69.coordinateMap F L I w)) =
      specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom (toSpecial L I w f)

def expectedTransported :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ), End (specialGroup L I w)

def expectedFiniteUnderlying : Prop :=
  ∀ (F I : Type) [Field F] [Fintype F] [Fintype I] [DecidableEq I] (w : I → ℤ),
    (SpecialLinearWeightedFrobeniusR69.frobenius F I w).hom.hom =
      overMap F (SpecialRing F I w) (SpecialRing F I w)
        (FiniteField.frobeniusAlgHom F (SpecialRing F I w))

def expectedComparison : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ),
    let R := SpecialRing F I w
    let S := SpecialRing L I w
    let E := SpecialLinearWeightedBaseChangeR69.equiv I F L w
    (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom.hom.hom =
      (overIso F L R).hom ≫ overMap L S (L ⊗[F] R) E.symm.toAlgHom

def expectedUnderlying : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ),
    (SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I w).hom.hom =
      overMap L (SpecialRing L I w) (SpecialRing L I w)
        (SpecialLinearWeightedFrobeniusTransportR69.coordinateMap F L I w)

def expectedPoint : Prop :=
  ∀ (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ) (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L I w).X),
    letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
    pointEquiv L I w A
      (x ≫ (SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I w).hom.hom) =
      specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom (pointEquiv L I w A x)

noncomputable def expectedCoordinateValue :=
  fun (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ) =>
    let R := SpecialRing F I w
    let E := SpecialLinearWeightedBaseChangeR69.equiv I F L w
    E.toAlgHom.comp ((tensorMap F L R R (FiniteField.frobeniusAlgHom F R)).comp
      E.symm.toAlgHom)

noncomputable def expectedTransportedValue :=
  fun (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype I] [DecidableEq I] (w : I → ℤ) =>
    (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).inv ≫
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp).map
        (SpecialLinearWeightedFrobeniusR69.frobenius F I w) ≫
      (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom

end ExpectedExpressions
end Resume69WeightedFrobeniusTransportAudit

run_cmd do
  liftTermElabM do
    let privateName := Lean.mkPrivateNameCore `Feit.SpecialLinearWeightedFrobeniusTransportR69
    for (target, expectedName, theoremKind) in #[
        (``SpecialLinearWeightedFrobeniusTransportR69.coordinateMap,
          ``Resume69WeightedFrobeniusTransportAudit.expectedCoordinateMap, false),
        (``SpecialLinearWeightedFrobeniusTransportR69.coordinate_square,
          ``Resume69WeightedFrobeniusTransportAudit.expectedSquare, true),
        (privateName `Feit.SpecialLinearWeightedFrobeniusTransportR69.restriction_square,
          ``Resume69WeightedFrobeniusTransportAudit.expectedRestriction, true),
        (``SpecialLinearWeightedFrobeniusTransportR69.coordinateMap_points,
          ``Resume69WeightedFrobeniusTransportAudit.expectedCoordinatePoints, true),
        (``SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius,
          ``Resume69WeightedFrobeniusTransportAudit.expectedTransported, false),
        (privateName `Feit.SpecialLinearWeightedFrobeniusTransportR69.finite_underlying,
          ``Resume69WeightedFrobeniusTransportAudit.expectedFiniteUnderlying, true),
        (privateName `Feit.SpecialLinearWeightedFrobeniusTransportR69.comparison_over,
          ``Resume69WeightedFrobeniusTransportAudit.expectedComparison, true),
        (``SpecialLinearWeightedFrobeniusTransportR69.transported_underlying,
          ``Resume69WeightedFrobeniusTransportAudit.expectedUnderlying, true),
        (``SpecialLinearWeightedFrobeniusTransportR69.transported_point,
          ``Resume69WeightedFrobeniusTransportAudit.expectedPoint, true)] do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
        throwError "Unexpected selected kind"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial selected declaration"
      let expectedConst ← getConstInfo expectedName
      if expectedConst.isUnsafe || expectedConst.isPartial then throwError "Unsafe/partial expectation"
      let .defnInfo expectedInfo := expectedConst
        | throwError "Missing independently written contract"
      unless info.levelParams.isEmpty && expectedInfo.levelParams.isEmpty do
        throwError "Unexpected contract universe"
      let expected := expectedInfo.value
      for e in #[info.type,expected] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean complete contract before comparison"
      Meta.check expected
      unless (← isDefEq info.type expected) do throwError "Independent whole TYPE differs"
      if theoremKind then
        unless (← isDefEq (← inferType expected) (mkSort .zero)) do
          throwError "Expected theorem proposition"
      for e in #[(← instantiateMVars info.type),(← instantiateMVars expected)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean complete contract after comparison"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"

run_cmd do
  liftTermElabM do
    for (target,expectedName) in #[
        (``SpecialLinearWeightedFrobeniusTransportR69.coordinateMap,
          ``Resume69WeightedFrobeniusTransportAudit.expectedCoordinateValue),
        (``SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius,
          ``Resume69WeightedFrobeniusTransportAudit.expectedTransportedValue)] do
      let info ← getConstInfo target
      let expectedConst ← getConstInfo expectedName
      if info.isUnsafe || info.isPartial || expectedConst.isUnsafe || expectedConst.isPartial then
        throwError "Unsafe/partial literal data"
      let .defnInfo actualInfo := info | throwError "Missing actual data definition"
      let .defnInfo expectedInfo := expectedConst | throwError "Missing independent data definition"
      unless actualInfo.levelParams.isEmpty && expectedInfo.levelParams.isEmpty do
        throwError "Unexpected data universe"
      let actual := actualInfo.value
      let expected := expectedInfo.value
      for e in #[actual,expected,info.type,expectedInfo.type] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean literal data before checking"
      Meta.check actual
      Meta.check expected
      let actualType ← inferType actual
      let expectedType ← inferType expected
      unless (← isDefEq actualType info.type) &&
          (← isDefEq expectedType expectedInfo.type) &&
          (← isDefEq info.type expectedInfo.type) do
        throwError "Literal data inferred/stored TYPE differs"
      unless (← isDefEq actual expected) do throwError "Literal whole VALUE differs"
      for e in #[actual,expected,info.type,expectedInfo.type,actualType,expectedType] do
        let e ← instantiateMVars e
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean literal data after comparison"
      logInfo m!"FEIT_EXACT_DATA_VALUE_PASS {target}"
      for (label,e) in #[("ACTUAL_VALUE",actual),("EXPECTED_VALUE",expected),
          ("ACTUAL_TYPE",info.type),("EXPECTED_TYPE",expectedInfo.type)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 65536 then throwError "Literal data display exceeds65536chars"
        logInfo m!"FEIT_DATA_{label} {target}: {rendered}"
        logInfo m!"FEIT_DATA_DISPLAY {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"

run_cmd do
  liftTermElabM do
    let privateName := Lean.mkPrivateNameCore `Feit.SpecialLinearWeightedFrobeniusTransportR69
    let selected := #[
      (``SpecialLinearWeightedFrobeniusTransportR69.coordinateMap, false),
      (``SpecialLinearWeightedFrobeniusTransportR69.coordinate_square, true),
      (privateName `Feit.SpecialLinearWeightedFrobeniusTransportR69.restriction_square, true),
      (``SpecialLinearWeightedFrobeniusTransportR69.coordinateMap_points, true),
      (``SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius, false),
      (privateName `Feit.SpecialLinearWeightedFrobeniusTransportR69.finite_underlying, true),
      (privateName `Feit.SpecialLinearWeightedFrobeniusTransportR69.comparison_over, true),
      (``SpecialLinearWeightedFrobeniusTransportR69.transported_underlying, true),
      (``SpecialLinearWeightedFrobeniusTransportR69.transported_point, true)]
    for (target,theoremKind) in selected do
      let info ← getConstInfo target
      if info.isUnsafe || info.isPartial || !info.levelParams.isEmpty then
        throwError "Selected safety/universe differs"
      unless (match info with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
        throwError "Selected declaration kind differs"
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected expression"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      for (label,e) in #[("TYPE",info.type),("VALUE",value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 65536 then throwError "Selected display exceeds65536chars"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
      forallTelescope info.type fun xs result => do
        for (x,i) in xs.toList.zipIdx do
          let decl ← getFVarLocalDecl x
          logInfo m!"FEIT_DOMAIN {target} {i} {decl.userName}: {decl.type}"
        logInfo m!"FEIT_RESULT {target} domains={xs.size}: {result}"

feit_assert_module_axioms Feit.SpecialLinearWeightedFrobeniusTransportR69

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.SpecialLinearWeightedFrobeniusTransportR69
    | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
  unless data.constNames.size ≥ 9 do throwError "Module inventory has too few declarations"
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
