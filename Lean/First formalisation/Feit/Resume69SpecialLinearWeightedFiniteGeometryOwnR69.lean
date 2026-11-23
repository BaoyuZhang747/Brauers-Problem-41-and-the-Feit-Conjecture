import Feit.AxiomGate
import Feit.SpecialLinearWeightedFiniteGeometryR69

/-! Four independent whole contracts for the actual weighted determinant-one
coordinate ring and group scheme. Stored expressions and the entire module
inventory are checked; printer omissions remain separately disclosed. -/
open Lean Meta Elab Command
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69SpecialLinearWeightedFiniteGeometryOwnR69

private def expectedCoordinate : Prop :=
  ∀ (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ),
    Algebra.FiniteType K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I w)

private def expectedFiniteType : Prop :=
  ∀ (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ),
    LocallyOfFiniteType (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X.hom

private def expectedQuasiCompact : Prop :=
  ∀ (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ),
    QuasiCompact (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X.hom

private def expectedClosedDiagonal : Prop :=
  ∀ (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ),
    IsClosedImmersion
      (pullback.diagonal (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X.hom)

run_cmd do
  liftTermElabM do
    let entries : Array (Name × Name) := #[
      (``SpecialLinearWeightedFiniteGeometryR69.coordinate_finiteType, ``expectedCoordinate),
      (``SpecialLinearWeightedFiniteGeometryR69.locallyOfFiniteType, ``expectedFiniteType),
      (``SpecialLinearWeightedFiniteGeometryR69.quasiCompact, ``expectedQuasiCompact),
      (``SpecialLinearWeightedFiniteGeometryR69.closedDiagonal, ``expectedClosedDiagonal)]
    for (target, expectedName) in entries do
      let info ← getConstInfo target
      let .thmInfo actual ← pure info
        | throwError "Selected original geometric claim is not a theorem: {target}"
      let expectedInfo ← getConstInfo expectedName
      let .defnInfo expectedDef ← pure expectedInfo
        | throwError "Missing independently written complete expected contract"
      unless info.levelParams.isEmpty && expectedInfo.levelParams.isEmpty do
        throwError "Expected exactly Type0 K and I, without universe parameters"
      if info.isUnsafe || info.isPartial || expectedInfo.isUnsafe || expectedInfo.isPartial then
        throwError "Unsafe or partial selected declaration or expected contract"
      let expected := expectedDef.value
      for e in #[actual.type, actual.value, expected] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean pre-comparison TYPE, VALUE or expected contract: {target}"
      Meta.check actual.type
      Meta.check actual.value
      Meta.check expected
      unless ← isDefEq actual.type expected do
        throwError "Whole stored TYPE differs from the independent original contract: {target}"
      unless ← isDefEq (← inferType actual.value) actual.type do
        throwError "Stored proof VALUE does not have the whole selected TYPE: {target}"
      for e in #[(← instantiateMVars actual.type), (← instantiateMVars actual.value),
          (← instantiateMVars expected)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison TYPE, VALUE or expected contract: {target}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={actual.type.hasSorry} typeSynthetic={actual.type.hasSyntheticSorry} typeMVar={actual.type.hasMVar} typeFVar={actual.type.hasFVar} typeLoose={actual.type.hasLooseBVars} valueSorry={actual.value.hasSorry} valueSynthetic={actual.value.hasSyntheticSorry} valueMVar={actual.value.hasMVar} valueFVar={actual.value.hasFVar} valueLoose={actual.value.hasLooseBVars}"
      logInfo m!"FEIT_KIND_SAFETY {target}: theorem; unsafe={info.isUnsafe}; partial={info.isPartial}; universes={info.levelParams}"
      let axioms ← Lean.collectAxioms target
      for axiomName in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
          throwError "Unexpected selected axiom {target}: {axiomName}"
      logInfo m!"FEIT_EXPORTED_AXIOMS {target}: {axioms}"
      for (label,e) in #[("TYPE",actual.type), ("BODY",actual.value), ("EXPECTED",expected)] do
        let rendered := (← ppExpr e).pretty
        logInfo m!"FEIT_SELECTED_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length}; hasEllipsis={rendered.contains '⋯'}"
      forallTelescope actual.type fun xs result => do
        unless xs.size == 6 do
          throwError "Expected six original K/I/ring/finite-index/decidability/weight domains"
        for (x,i) in xs.toList.zipIdx do
          let decl ← getFVarLocalDecl x
          logInfo m!"FEIT_DOMAIN {target} {i} {decl.userName}: {decl.type}"
          if ← isDefEq decl.type result then
            throwError "Selected theorem takes its own conclusion as a premise"
        logInfo m!"FEIT_RESULT {target}: {result}"
      logInfo m!"FEIT_COMPLETE_TYPE_PASS {target}: domains=6; original literal ring/group preserved"

end Feit.Resume69SpecialLinearWeightedFiniteGeometryOwnR69

feit_assert_module_axioms Feit.SpecialLinearWeightedFiniteGeometryR69

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.SpecialLinearWeightedFiniteGeometryR69
  let some moduleIndex := env.getModuleIdx? moduleName
    | throwError "Missing exact original mathematics module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing unfiltered module inventory"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial inventory declaration: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Valueless declaration in this theorem/definition-only module: {declaration}"
    let kind ← match info with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | _ => throwError "Unexpected stored inventory kind: {declaration}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory TYPE or VALUE: {declaration}"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    logInfo m!"FEIT_INVENTORY_FLAGS {declaration}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName}: {moduleData.constNames.size}"
