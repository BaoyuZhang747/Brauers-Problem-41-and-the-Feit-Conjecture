import Feit.AxiomGate
import Feit.E6TwoOriginalOuterIntersectionR69

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E6TwoOriginalOuterIntersectionOwnR69
open E6TwoOriginalOuterIntersectionR69 E6TwoOriginalCOMP4HalfPowersR69

/- Four complete expected propositions are source-contract backprojections,
independently reviewed before admission. The closed table bound covers exactly
the positive202 labels. The main retains the original SAME objects and returned
equivalences, with one raw published index-two input. Actual original model,
joint chart and COMP3 interpretation remain application obligations.
Whole propositions, TYPE/VALUE checks, ten closure flags, axioms and the full
unfiltered stored-value inventory are checked. No raw provider-name scan. -/
private def expectedBound : Prop :=
  ∀ i : Fin 202, coverFusion (i.val + 1) ≤ 174

private def expectedCyclic : Prop :=
  ∀
    {A : Type*} [Group A] (T : Subgroup A) [T.Normal]
    (hIndex : T.index = 2) (x : A) (hx : x ∉ T)
    {y : A} (hyX : y ∈ Subgroup.zpowers x) (hyT : y ∈ T),
    y ∈ Subgroup.zpowers (x ^ 2)

private def expectedConfiguration : Prop :=
  ∀
    {A : Type*} [Group A] (T : Subgroup A) [T.Normal]
    (hIndex : T.index = 2) (z : A) (hzT : z ∈ T) (x : A) (hx : x ∉ T)
    (eH : (Subgroup.zpowers z × Subgroup.zpowers x) ≃*
      ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers x))
    (heH : ∀ u : Subgroup.zpowers z, ∀ v : Subgroup.zpowers x,
      ((eH (u, v) : ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers x)) : A) =
        (u : A) * (v : A)),
    x ^ 2 ∈ T ∧
    (Subgroup.zpowers z ⊔ Subgroup.zpowers x) ⊓ T =
      Subgroup.zpowers z ⊔ Subgroup.zpowers (x ^ 2) ∧
    (∀ a : A, ∃ h : ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers x),
      ∃ u : T, (h : A) * (u : A) = a) ∧
    (Subgroup.zpowers z ⊔ Subgroup.zpowers x) ⊔ T = ⊤

private def expectedMain : Prop :=
  ∀
    {B : Type} [Group B] [Finite B]
    (t : B) (ht : orderOf t = 2)
    (T : Subgroup (Subgroup.centralizer ({t} : Set B))) [T.Normal]
    (extensionChart : ConjClasses (Subgroup.centralizer ({t} : Set B)) ≃ Fin 320)
    (coverChart : ConjClasses T ≃ Fin 202)
    (z : Subgroup.center T) (hz : orderOf (z : T) = 2)
    (hzClass : classLabel coverChart (z : T) = 2)
    (hFusion : ∀ y : T,
      classLabel extensionChart (y : Subgroup.centralizer ({t} : Set B)) =
        coverFusion (classLabel coverChart y))
    (hPowerTwo : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 2) = extensionPowerTwo (classLabel extensionChart y))
    (hPowerSeven : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 7) = extensionPowerSeven (classLabel extensionChart y))
    (hPowerSeventeen : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 17) = extensionPowerSeventeen (classLabel extensionChart y))
    (x : Fin 3 → Subgroup.centralizer ({t} : Set B))
    (hClassZero : classLabel extensionChart (x 0) = 175)
    (hClassOne : classLabel extensionChart (x 1) = 291)
    (hClassTwo : classLabel extensionChart (x 2) = 303)
    (hOrderZero : orderOf (x 0) = 2)
    (hOrderOne : orderOf (x 1) = 28)
    (hOrderTwo : orderOf (x 2) = 34)
    {S : Type} [Group S]
    (piCover : T →* S) (hOnto : Function.Surjective piCover)
    (hCentreless : Subgroup.center S = ⊥)
    (hCentralKernel : piCover.ker ≤ Subgroup.center T)
    (hKernelTwo : Nat.card piCover.ker = 2)
    (hIndex : T.index = 2),
    Subgroup.center T = Subgroup.zpowers (z : T) ∧
    ((z : T) : Subgroup.centralizer ({t} : Set B)) ∈
      Subgroup.center (Subgroup.centralizer ({t} : Set B)) ∧
    ∀ j : Fin 3,
      let Z := Subgroup.zpowers ((z : T) : Subgroup.centralizer ({t} : Set B))
      let X := Subgroup.zpowers (x j)
      let X2 := Subgroup.zpowers ((x j) ^ 2)
      Disjoint X Z ∧ Disjoint X2 Z ∧ (Z ⊔ X2 ≤ Z ⊔ X) ∧
      ∃ eH : (Z × X) ≃* ↥(Z ⊔ X), ∃ eM : (Z × X2) ≃* ↥(Z ⊔ X2),
        (∀ u : Z, ∀ v : X,
          ((eH (u, v) : ↥(Z ⊔ X)) : Subgroup.centralizer ({t} : Set B)) =
            (u : Subgroup.centralizer ({t} : Set B)) * v) ∧
        (∀ u : Z, ∀ v : X2,
          ((eM (u, v) : ↥(Z ⊔ X2)) : Subgroup.centralizer ({t} : Set B)) =
            (u : Subgroup.centralizer ({t} : Set B)) * v) ∧
        x j ∉ T ∧ (x j) ^ 2 ∈ T ∧
        (Z ⊔ X) ⊓ T = Z ⊔ X2 ∧
        (∀ a : Subgroup.centralizer ({t} : Set B),
          ∃ h : ↥(Z ⊔ X), ∃ u : T,
            (h : Subgroup.centralizer ({t} : Set B)) *
              (u : Subgroup.centralizer ({t} : Set B)) = a) ∧
        (Z ⊔ X) ⊔ T = ⊤

run_cmd do
  liftTermElabM do
    let ns := `Feit.E6TwoOriginalOuterIntersectionR69
    let entries : Array (Name × Name × Nat × Nat) := #[
      ((Lean.mkPrivateNameCore ns (ns ++ `coverFusion_bound)), ``expectedBound, 1, 0),
      ((Lean.mkPrivateNameCore ns (ns ++ `cyclic_member_square_of_index_two)), ``expectedCyclic, 10, 1),
      ((Lean.mkPrivateNameCore ns (ns ++ `outer_configuration)), ``expectedConfiguration, 11, 1),
      (``E6TwoOriginalOuterIntersectionR69.original_selected_outer_configuration, ``expectedMain, 31, 0)]
    for (target, expectedName, expectedDomains, expectedLevels) in entries do
      let info ← getConstInfo target
      let .thmInfo _ ← pure info
        | throwError "Expected selected theorem: {target}"
      let some actualValue := info.value? (allowOpaque := true)
        | throwError "Missing selected theorem VALUE: {target}"
      let expectedInfo ← getConstInfo expectedName
      let .defnInfo expectedDef ← pure expectedInfo
        | throwError "Missing complete expected proposition: {target}"
      if info.isUnsafe || info.isPartial || expectedInfo.isUnsafe || expectedInfo.isPartial then
        throwError "Unsafe or partial selected theorem/expectation: {target}"
      unless info.levelParams.length == expectedLevels &&
          expectedInfo.levelParams.length == expectedLevels do
        throwError "Unexpected rigid universe count: {target}"
      let levels := info.levelParams.map Level.param
      let expectedType := expectedDef.value.instantiateLevelParams expectedInfo.levelParams levels
      for e in #[info.type, actualValue, expectedType] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean complete TYPE/VALUE/expectation: {target}"
      Meta.check info.type
      Meta.check actualValue
      Meta.check expectedType
      unless ← isDefEq info.type expectedType do
        throwError "Whole expected TYPE mismatch: {target}"
      unless ← isDefEq (← inferType actualValue) info.type do
        throwError "Stored theorem VALUE has different TYPE: {target}"
      for e in #[(← instantiateMVars info.type), (← instantiateMVars actualValue),
          (← instantiateMVars expectedType)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison expression: {target}"
      let axioms ← Lean.collectAxioms target
      for axiomName in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
          throwError "Unexpected selected axiom: {target}: {axiomName}"
      logInfo m!"FEIT_SELECTED_KIND {target}: theorem=true; unsafe={info.isUnsafe}; partial={info.isPartial}; levels={info.levelParams}"
      logInfo m!"FEIT_RIGID_UNIVERSES {target}: expected={expectedInfo.levelParams}; actual={info.levelParams}; positional={levels}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={actualValue.hasSorry} valueSynthetic={actualValue.hasSyntheticSorry} valueMVar={actualValue.hasMVar} valueFVar={actualValue.hasFVar} valueLoose={actualValue.hasLooseBVars}"
      logInfo m!"FEIT_AXIOMS {target}: {axioms}"
      for (label, e) in #[("TYPE", info.type), ("BODY", actualValue), ("EXPECTED_TYPE", expectedType)] do
        let rendered := (← ppExpr e).pretty
        logInfo m!"FEIT_SELECTED_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length}; hasEllipsis={rendered.contains '⋯'}"
      forallTelescope info.type fun xs result => do
        unless xs.size == expectedDomains do
          throwError "Unexpected complete initial forall domain count: {target}: {xs.size}"
        for (x, i) in xs.toList.zipIdx do
          let d ← getFVarLocalDecl x
          logInfo m!"FEIT_DOMAIN {target} {i} {d.userName}: {d.type}"
          if ← isDefEq d.type result then
            throwError "Theorem takes its conclusion directly: {target}"
        logInfo m!"FEIT_RESULT {target}: {result}"
      logInfo m!"FEIT_COMPLETE_CONTRACT_PASS {target}: domains={expectedDomains}; levels={expectedLevels}"

end Feit.Resume69E6TwoOriginalOuterIntersectionOwnR69

feit_assert_module_axioms Feit.E6TwoOriginalOuterIntersectionR69

run_cmd do
  liftTermElabM do
    let env ← getEnv
    let moduleName := `Feit.E6TwoOriginalOuterIntersectionR69
    let some moduleIndex := env.getModuleIdx? moduleName
      | throwError "Missing exact intersection mathematical module"
    let some moduleData := env.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing complete module inventory"
    unless moduleData.constNames.size ≥ 4 do
      throwError "Module inventory lacks the four authored theorem values"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial inventory declaration: {declaration}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Valueless declaration in this theorem-only module: {declaration}"
      let kind ← match info with
        | .thmInfo _ => pure "theorem"
        | .defnInfo _ => pure "definition"
        | _ => throwError "Unexpected inventory declaration kind: {declaration}"
      for e in #[info.type, value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean inventory TYPE/VALUE: {declaration}"
      Meta.check info.type
      Meta.check value
      unless ← isDefEq (← inferType value) info.type do
        throwError "Inventory VALUE has different TYPE: {declaration}"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      logInfo m!"FEIT_INVENTORY_FLAGS {declaration}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      logInfo m!"FEIT_INVENTORY_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_INVENTORY_BODY {declaration}: {value}"
    logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName}: {moduleData.constNames.size}"
