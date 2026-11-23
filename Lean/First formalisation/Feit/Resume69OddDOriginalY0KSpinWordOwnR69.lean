import Feit.AxiomGate
import Feit.OddDOriginalY0KSpinWordR69

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69OddDOriginalY0KSpinWordOwnR69
open Module OddDOriginalY0DualComponentWordsR69

/- Whole explicit expected contracts, not runtime TYPE captures. The main is
a source-backed literal contract; the two cached contracts are independently
transcribed from their accepted stored TYPEs and source signatures. The actual
dual model, original word dictionary and rational regular caller remain separate.
No positive proof-name scan substitutes for whole TYPE and BODY review. -/
private def expectedMain : Prop :=
  ∀
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (B : Basis (Index s c) K V)
    (iota : V →ₗ[K] C) (cliff : H →* C) (hCliff : Function.Injective cliff)
    (SO : Subgroup (V ≃ₗ[K] V)) (natural : H →* SO)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (z : Subgroup.center H) (hScalar : cliff (z : H) = -1)
    (Tminus : H) (R : Fin c → H) (zeta : K)
    (hMinus : cliff Tminus = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (b : H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true)))),
    let S : H := Tminus * (List.ofFn R).prod
    b * Tminus * b⁻¹ = (z : H) * Tminus ∧
    (∀ j, b * R j * b⁻¹ = R j) ∧
    b * S * b⁻¹ = (z : H) * S

private def expectedCliffType :=
  ∀ {K C H : Type*} [Field K] [Ring C] [Algebra K C] [Group H]
    (cliff : H →* C) (g : H), C →ₐ[K] C

private def expectedScalarType : Prop :=
  ∀ {K C I : Type*} [Field K] [Ring C] [Algebra K C]
    (a : I → K) (v : I → C) (L : List I),
    (L.map (fun i => algebraMap K C (a i) * v i)).prod =
      algebraMap K C (L.map a).prod * (L.map v).prod

run_cmd do
  liftTermElabM do
    let parent := `Feit.OddDOriginalY0DualComponentWordsR69
    let entries : Array (Name × Name × Bool × Nat × Nat) := #[
      (``OddDOriginalY0KSpinWordR69.original_two_letter_spin_discrepancy, ``expectedMain, true, 32, 4),
      (Lean.mkPrivateNameCore parent (parent ++ `cliffConj), ``expectedCliffType, false, 9, 3),
      (Lean.mkPrivateNameCore parent (parent ++ `scalar_word), ``expectedScalarType, true, 9, 3)]
    for (target, expectedName, isTheorem, expectedDomains, expectedLevels) in entries do
      let info ← getConstInfo target
      let some actualValue := info.value? (allowOpaque := true)
        | throwError "Missing complete selected TYPE/VALUE: {target}"
      if isTheorem then
        match info with
        | .thmInfo _ => pure ()
        | _ => throwError "Expected selected theorem: {target}"
      else
        match info with
        | .defnInfo _ => pure ()
        | _ => throwError "Expected cached algebra-hom definition: {target}"
      let expectedInfo ← getConstInfo expectedName
      let .defnInfo expectedDef ← pure expectedInfo
        | throwError "Missing complete explicit expected TYPE: {target}"
      if info.isUnsafe || info.isPartial || expectedInfo.isUnsafe || expectedInfo.isPartial then
        throwError "Unsafe or partial selected declaration/expectation: {target}"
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
        throwError "Stored VALUE has different TYPE: {target}"
      for e in #[(← instantiateMVars info.type), (← instantiateMVars actualValue),
          (← instantiateMVars expectedType)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison expression: {target}"
      let axioms ← Lean.collectAxioms target
      for axiomName in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
          throwError "Unexpected selected axiom: {target}: {axiomName}"
      logInfo m!"FEIT_SELECTED_KIND {target}: theorem={isTheorem}; unsafe={info.isUnsafe}; partial={info.isPartial}"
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
          if isTheorem then
            if ← isDefEq d.type result then
              throwError "Theorem takes its conclusion directly: {target}"
        logInfo m!"FEIT_RESULT {target}: {result}"
      logInfo m!"FEIT_COMPLETE_CONTRACT_PASS {target}: domains={expectedDomains}; levels={expectedLevels}"

end Feit.Resume69OddDOriginalY0KSpinWordOwnR69

feit_assert_module_axioms Feit.OddDOriginalY0KSpinWordR69

run_cmd do
  liftTermElabM do
    let env ← getEnv
    let moduleName := `Feit.OddDOriginalY0KSpinWordR69
    let some moduleIndex := env.getModuleIdx? moduleName
      | throwError "Missing exact KWORD mathematical module"
    let some moduleData := env.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing complete module inventory"
    unless moduleData.constNames.contains ``Feit.OddDOriginalY0KSpinWordR69.original_two_letter_spin_discrepancy do
      throwError "Module inventory lacks the original theorem"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial inventory declaration: {declaration}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Valueless declaration in this theorem/macro module: {declaration}"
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
