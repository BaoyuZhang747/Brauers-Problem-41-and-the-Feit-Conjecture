import Feit.AxiomGate
import Feit.SpecialLinearWeightedFrobeniusR69

/-! Independent complete finite weighted Frobenius contracts and the exact
point-power data. All owned declarations remain in the unfiltered inventory.
Displayed proof terms may contain printer omissions; no provenance scan is
used as a substitute for the complete contracts or data equality. -/
open Lean Meta Elab Command
open Feit CategoryTheory AlgebraicGeometry Opposite
open SpecialLinearCentralizerHopfR6 SpecialLinearWeightBlocksR6
open SpecialLinearCentralizerSchemeR6
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Resume69WeightedFrobeniusAudit

def expectedFrobenius :=
  ∀ (F I : Type) [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    (w : I → ℤ), End (specialGroup F I w)

def expectedPoint : Prop :=
  ∀ (F I : Type) [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    (w : I → ℤ) (A : CommAlgCat F)
    (x : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I w).X),
    pointEquiv F I w A
      (x ≫ (SpecialLinearWeightedFrobeniusR69.frobenius F I w).hom.hom) =
      specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
        (pointEquiv F I w A x)

def expectedAllTest : Prop :=
  ∀ (F I : Type) [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    (w : I → ℤ) (A : CommAlgCat F)
    (x : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I w).X),
    x ≫ (SpecialLinearWeightedFrobeniusR69.frobenius F I w).hom.hom =
      (algSpec (CommRingCat.of F)).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom F A)).op ≫ x

noncomputable def expectedPointPower :=
  fun (F I : Type) [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    (w : I → ℤ) (A : Type) [CommRing A] [Algebra F A] =>
    specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
end Resume69WeightedFrobeniusAudit

run_cmd do
  liftTermElabM do
    for (target, expectedName, theoremKind) in #[
        (``SpecialLinearWeightedFrobeniusR69.frobenius,
          ``Resume69WeightedFrobeniusAudit.expectedFrobenius, false),
        (``SpecialLinearWeightedFrobeniusR69.frobenius_point,
          ``Resume69WeightedFrobeniusAudit.expectedPoint, true),
        (``SpecialLinearWeightedFrobeniusR69.frobenius_all_test,
          ``Resume69WeightedFrobeniusAudit.expectedAllTest, true)] do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
        throwError "Unexpected public kind"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial public declaration"
      let .defnInfo expectedInfo ← getConstInfo expectedName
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
    let target := Lean.mkPrivateNameCore `Feit.SpecialLinearWeightedFrobeniusR69
      `Feit.SpecialLinearWeightedFrobeniusR69.pointPower
    let info ← getConstInfo target
    let .defnInfo actualInfo := info | throwError "Missing owned pointPower definition"
    let expectedConst ← getConstInfo ``Resume69WeightedFrobeniusAudit.expectedPointPower
    let .defnInfo expectedInfo := expectedConst | throwError "Missing independent point-power data"
    if info.isUnsafe || info.isPartial || expectedConst.isUnsafe || expectedConst.isPartial then
      throwError "Unsafe/partial point-power data"
    unless actualInfo.levelParams.isEmpty && expectedInfo.levelParams.isEmpty do
      throwError "Unexpected point-power universe"
    let actual := actualInfo.value
    let expected := expectedInfo.value
    for e in #[actual,expected,info.type,expectedInfo.type] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean point-power data before checking"
    Meta.check actual
    Meta.check expected
    let actualType ← inferType actual
    let expectedType ← inferType expected
    unless (← isDefEq actualType info.type) &&
        (← isDefEq expectedType expectedInfo.type) &&
        (← isDefEq info.type expectedInfo.type) do
      throwError "Point-power complete inferred/stored TYPE differs"
    unless (← isDefEq actual expected) do throwError "Point-power whole VALUE differs"
    for e in #[actual,expected,info.type,expectedInfo.type,actualType,expectedType] do
      let e ← instantiateMVars e
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean point-power data after comparison"
    logInfo m!"FEIT_EXACT_POINT_POWER_VALUE_PASS {target}"
    for (label,e) in #[("ACTUAL_VALUE",actual),("EXPECTED_VALUE",expected),
        ("ACTUAL_TYPE",info.type),("EXPECTED_TYPE",expectedInfo.type)] do
      let rendered := (← ppExpr e).pretty
      if rendered.length > 65536 then throwError "Point-power display exceeds65536chars"
      logInfo m!"FEIT_POINT_POWER_{label}: {rendered}"
      logInfo m!"FEIT_POINT_POWER_DISPLAY {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"

run_cmd do
  liftTermElabM do
    let privateName := Lean.mkPrivateNameCore `Feit.SpecialLinearWeightedFrobeniusR69
    let selected := #[
      (``SpecialLinearWeightedFrobeniusR69.frobenius, false),
      (``SpecialLinearWeightedFrobeniusR69.frobenius_point, true),
      (``SpecialLinearWeightedFrobeniusR69.frobenius_all_test, true),
      (privateName `Feit.SpecialLinearWeightedFrobeniusR69.pointPower, false),
      (privateName `Feit.SpecialLinearWeightedFrobeniusR69.pointPower_natural, true),
      (privateName `Feit.SpecialLinearWeightedFrobeniusR69.pointsMap, false),
      (privateName `Feit.SpecialLinearWeightedFrobeniusR69.representedMap, false),
      (privateName `Feit.SpecialLinearWeightedFrobeniusR69.coordinateMonMap, false),
      (privateName `Feit.SpecialLinearWeightedFrobeniusR69.coordinateGroupMap, false),
      (privateName `Feit.SpecialLinearWeightedFrobeniusR69.coordinateGroupMap_point, true)]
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

feit_assert_module_axioms Feit.SpecialLinearWeightedFrobeniusR69

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.SpecialLinearWeightedFrobeniusR69
    | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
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
