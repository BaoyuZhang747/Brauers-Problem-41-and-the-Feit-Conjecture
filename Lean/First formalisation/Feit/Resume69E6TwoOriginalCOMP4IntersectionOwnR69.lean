import Feit.AxiomGate
import Feit.E6TwoOriginalCOMP4IntersectionR69

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E6TwoOriginalCOMP4IntersectionOwnR69
open E6TwoOriginalCOMP4IntersectionR69 E6TwoOriginalCOMP4HalfPowersR69

/- These six complete expected propositions are explicit source-contract
backprojections, independently reviewed before admission. They are not runtime
TYPE captures or independently devised mathematical statements. The main keeps
the SAME COMP4 objects and structural cover inputs. Actual printed-model and
COMP3 interpretation remains an original application obligation.
Whole propositions, raw closure, values and the complete module inventory are
checked. No bounded proof-name occurrence search is used. -/
private def expectedCentre : Prop :=
  ∀
    {D S : Type*} [Group D] [Finite D] [Group S]
    (piCover : D →* S) (hOnto : Function.Surjective piCover)
    (hCentreless : Subgroup.center S = ⊥)
    (hCentralKernel : piCover.ker ≤ Subgroup.center D)
    (hKernelTwo : Nat.card piCover.ker = 2)
    (z : Subgroup.center D) (hz : orderOf (z : D) = 2) ,
    Subgroup.center D = Subgroup.zpowers (z : D) ∧
      Nat.card (Subgroup.center D) = 2

private def expectedCentral : Prop :=
  ∀
    {A : Type*} [Group A] (T : Subgroup A) [T.Normal]
    (z : Subgroup.center T) (hz : orderOf (z : T) = 2)
    (hCentreTwo : Nat.card (Subgroup.center T) = 2) ,
    ((z : T) : A) ∈ Subgroup.center A

private def expectedExclusion : Prop :=
  ∀
    {A : Type*} [Group A] [Finite A] (x z : A)
    (hz : orderOf z = 2) (hx : orderOf x ≠ 0) (hEven : 2 ∣ orderOf x)
    (hHalf : x ^ (orderOf x / 2) ≠ z) , z ∉ Subgroup.zpowers x

private def expectedDisjoint : Prop :=
  ∀
    {A : Type*} [Group A] [Finite A] (X : Subgroup A) (z : A)
    (hz : orderOf z = 2) (hNot : z ∉ X) , Disjoint X (Subgroup.zpowers z)

private def expectedProduct : Prop :=
  ∀
    {A : Type*} [Group A] (Z X : Subgroup A)
    (hCentral : Z ≤ Subgroup.center A) (hDisjoint : Disjoint Z X) ,
    ∃ e : (Z × X) ≃* ↥(Z ⊔ X),
      ∀ u : Z, ∀ v : X, ((e (u, v) : ↥(Z ⊔ X)) : A) = (u : A) * (v : A)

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
    (hKernelTwo : Nat.card piCover.ker = 2) ,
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
            (u : Subgroup.centralizer ({t} : Set B)) * v)

run_cmd do
  liftTermElabM do
    let ns := `Feit.E6TwoOriginalCOMP4IntersectionR69
    let entries : Array (Name × Name × Nat × Nat) := #[
      ((Lean.mkPrivateNameCore ns (ns ++ `centre_from_double_cover)), ``expectedCentre, 12, 2),
      ((Lean.mkPrivateNameCore ns (ns ++ `included_central_of_centre_two)), ``expectedCentral, 7, 1),
      ((Lean.mkPrivateNameCore ns (ns ++ `halfpower_excludes_cyclic_membership)), ``expectedExclusion, 9, 1),
      ((Lean.mkPrivateNameCore ns (ns ++ `disjoint_of_involution_not_mem)), ``expectedDisjoint, 7, 1),
      ((Lean.mkPrivateNameCore ns (ns ++ `literal_multiplication_equiv)), ``expectedProduct, 6, 1),
      (``E6TwoOriginalCOMP4IntersectionR69.original_selected_intersections_and_products, ``expectedMain, 30, 0)]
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

end Feit.Resume69E6TwoOriginalCOMP4IntersectionOwnR69

feit_assert_module_axioms Feit.E6TwoOriginalCOMP4IntersectionR69

run_cmd do
  liftTermElabM do
    let env ← getEnv
    let moduleName := `Feit.E6TwoOriginalCOMP4IntersectionR69
    let some moduleIndex := env.getModuleIdx? moduleName
      | throwError "Missing exact intersection mathematical module"
    let some moduleData := env.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing complete module inventory"
    unless moduleData.constNames.size ≥ 6 do
      throwError "Module inventory lacks the six authored theorem values"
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
