import Feit.AxiomGate
import Feit.OddDOriginalY0DualComponentWordsR69

/-! Exact SAME-model dual block-swap audit. Complete input/result contracts,
rigid universe bijections and independent literal swap data are checked.
All owned and cached expressions remain subject to closure/axiom controls.
No bounded occurrence search is substituted for semantic TYPE/data equality;
source and actual output review remain necessary, including printer omissions. -/
noncomputable section
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
open Lean Meta Elab Command Module
open scoped Classical BigOperators
namespace Feit.Resume69OddDOriginalY0DualComponentWordsOwnR69
open OddDOriginalY0DualComponentWordsR69

local macro "ownSwapQuadratic" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0DualComponentWordsR69
    `Feit.OddDOriginalY0DualComponentWordsR69.swap_quadratic)).raw⟩
local macro "cachedSwapDet" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1NaturalInverterR67
    `Feit.OddDOriginalY1NaturalInverterR67.swap_det)).raw⟩

private def expectedSwapData (s c : ℕ) : Equiv.Perm (Index s c) :=
  Equiv.sumCongr
    (Equiv.prodCongrRight (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true))
    (Equiv.refl _)

private def expectedBlockType :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s c : ℕ} (B : Basis (Index s c) K V) (Q : QuadraticForm K V)
    (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1), SO

private def expectedBlockData {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s c : ℕ} (B : Basis (Index s c) K V) (Q : QuadraticForm K V)
    (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1) : SO :=
  ⟨B.equiv B (expectedSwapData s c), (hSO _).mpr
    ⟨ownSwapQuadratic B Q hQ, cachedSwapDet B⟩⟩

private def expectedCachedSwap := ∀ (s c : ℕ), Equiv.Perm (Index s c)

private def expectedSwapDet : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s c : ℕ} (B : Basis (Index s c) K V),
    LinearMap.det (B.equiv B (expectedSwapData s c)).toLinearMap = 1

private def expectedReflection : Prop :=
  ∀ {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq I]
    (B : Basis I K V) (r : I → V ≃ₗ[K] V)
    (h : ∀ i j, r i (B j) = ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (L : List I) (j : I),
    (L.map r).prod (B j) =
      ((-1 : K) ^ ((L.map (fun i => if i = j then 1 else 0)).sum)) • B j

private def expectedCommuteProd : Prop :=
  ∀ {M : Type*} [Monoid M] (x : M) (L : List M),
    (∀ v ∈ L, x * v = v * x) → x * L.prod = L.prod * x

private def expectedPairSquare : Prop :=
  ∀ {A : Type*} [Ring A] (u v : A) (hu : u * u = 1) (hv : v * v = 1)
    (huv : u * v = -(v * u)), (u * v) * (u * v) = -1

private def expectedPairCommute : Prop :=
  ∀ {A : Type*} [Ring A] (u v x : A)
    (hux : u * x = -(x * u)) (hvx : v * x = -(x * v)),
    (u * v) * x = x * (u * v)

private def expectedEvenSquare : Prop :=
  ∀ {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a : ℕ) (L : List A) (hlen : L.length = 2 * a)
    (hsq : ∀ v ∈ L, v * v = 1)
    (hanti : L.Pairwise (fun u v => u * v = -(v * u))),
    L.prod * L.prod = algebraMap K A ((-1 : K) ^ a)

private def expectedMain : Prop :=
  ∀ {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (B : Basis (Index s c) K V)
    (Q : QuadraticForm K V) (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    (cliff : H →* C) (hCliff : Function.Injective cliff)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1)
    (natural : H →* SO) (hOnto : Function.Surjective natural)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (z omega : Subgroup.center H) (hScalar : cliff (z : H) = -1)
    (bPrime Tminus Tplus : H) (R : Fin c → H)
    (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)
    (hPrime : cliff bPrime = iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => iota (B (.inr (j, true))))).prod)
    (hMinus : cliff Tminus = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hPlus : cliff Tplus = (List.ofFn (fun i => iota (B (.inl (i, false))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (hVolume : cliff (omega : H) = cliff Tplus * cliff Tminus *
      (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod),
    let W : SO := blockSwap B Q hQ SO hSO
    let gNat : SO := natural bPrime * W
    let S : H := Tminus * (List.ofFn R).prod
    ∃ gSpin : H, natural gSpin = gNat ∧
      gSpin * Tminus * gSpin⁻¹ = (z : H) ^ c * Tplus ∧
      cliff (gSpin * (List.ofFn R).prod * gSpin⁻¹) =
        algebraMap K C ((-1 : K) ^ c) *
          (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod *
          cliff (List.ofFn R).prod ∧
      gSpin * S * gSpin⁻¹ = (z : H) ^ (s ^ 2) * (omega : H) * S

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.OddDOriginalY0DualComponentWordsR69
    let y1 := Lean.mkPrivateNameCore `Feit.OddDOriginalY1NaturalInverterR67
    let y0 := Lean.mkPrivateNameCore `Feit.OddDOriginalY0RationalInverterR66
    let clean (tag : String) (e : Expr) : MetaM Unit := do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean {tag}"
    let rec binderShape (fuel : Nat) (a e : Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Binder-shape limit128"
      | fuel+1 =>
        match a,e with
        | .mdata _ a,e => binderShape fuel a e
        | a,.mdata _ e => binderShape fuel a e
        | .forallE _ _ ab ai,.forallE _ _ eb ei =>
          unless ai == ei do throwError "Exact binder visibility differs"
          binderShape fuel ab eb
        | .letE an _ _ ab _,.letE en _ _ eb _ =>
          unless an == en do throwError "Constructed let identity differs"
          binderShape fuel ab eb
        | .forallE ..,_ | _,.forallE .. | .letE ..,_ | _,.letE .. =>
          throwError "Exact forall/let shape differs"
        | _,_ => pure ()
    let rigidBijection (actual : List Name) (fresh : List Level) : MetaM Unit := do
      let actualLevels := actual.map Level.param
      let solved ← fresh.mapM instantiateLevelMVars
      unless solved.length == actualLevels.length &&
          solved.all (fun l => actualLevels.contains l) &&
          actualLevels.all (fun l => solved.contains l) do
        throwError "Universe parameters do not form a rigid bijection: {solved}/{actualLevels}"
    for (target,expectedName) in #[
        (moduleName ++ `original_block_swap_spin_discrepancy, ``expectedMain),
        (moduleName ++ `blockSwap, ``expectedBlockType),
        (y1 `Feit.OddDOriginalY1NaturalInverterR67.swapIndex, ``expectedCachedSwap),
        (y1 `Feit.OddDOriginalY1NaturalInverterR67.swap_det, ``expectedSwapDet),
        (y1 `Feit.OddDOriginalY1NaturalInverterR67.reflection_word_apply, ``expectedReflection),
        (y0 `Feit.OddDOriginalY0RationalInverterR66.hprime_commute_prod, ``expectedCommuteProd),
        (y0 `Feit.OddDOriginalY0RationalInverterR66.hprime_pair_square, ``expectedPairSquare),
        (y0 `Feit.OddDOriginalY0RationalInverterR66.hprime_pair_commute, ``expectedPairCommute),
        (y0 `Feit.OddDOriginalY0RationalInverterR66.even_word_square, ``expectedEvenSquare)] do
      let ai ← getConstInfo target
      let ei ← getConstInfo expectedName
      let some ev := ei.value? (allowOpaque := true) | throwError "Missing independent contract"
      unless ai.levelParams.length == ei.levelParams.length do throwError "Universe arity differs"
      clean "stored TYPE" ai.type
      clean "independent contract" ev
      let ec ← mkConstWithFreshMVarLevels expectedName
      let expected := ev.instantiateLevelParams ei.levelParams ec.constLevels!
      let actual := ai.type.instantiateLevelParams ai.levelParams (ai.levelParams.map Level.param)
      Meta.check expected
      unless (← isDefEq actual expected) do throwError "Full TYPE differs: {target}"
      rigidBijection ai.levelParams ec.constLevels!
      let expected ← instantiateMVars expected
      clean "checked expected TYPE" expected
      binderShape 128 actual expected
      logInfo m!"FEIT_EXACT_TYPE {target} expected={expectedName} rigidUniverseBijection=true"
    for (target,expectedName) in #[
        (moduleName ++ `swapIndex, ``expectedSwapData),
        (moduleName ++ `blockSwap, ``expectedBlockData)] do
      let ai ← getConstInfo target
      let ei ← getConstInfo expectedName
      let .defnInfo _ := ai | throwError "Expected owned data definition"
      let .defnInfo _ := ei | throwError "Expected independent data definition"
      let some av := ai.value? (allowOpaque := true) | throwError "Missing actual data"
      let some ev := ei.value? (allowOpaque := true) | throwError "Missing expected data"
      unless ai.levelParams.length == ei.levelParams.length do throwError "Data universe arity differs"
      for e in #[av,ev,ai.type,ei.type] do clean "stored data" e
      let ec ← mkConstWithFreshMVarLevels expectedName
      let expected := ev.instantiateLevelParams ei.levelParams ec.constLevels!
      let expectedType := ei.type.instantiateLevelParams ei.levelParams ec.constLevels!
      let actual := av.instantiateLevelParams ai.levelParams (ai.levelParams.map Level.param)
      Meta.check actual
      Meta.check expected
      unless (← isDefEq ai.type expectedType) &&
          (← isDefEq (← inferType actual) ai.type) &&
          (← isDefEq (← inferType expected) expectedType) &&
          (← isDefEq actual expected) do throwError "Literal SAME data differs: {target}"
      rigidBijection ai.levelParams ec.constLevels!
      for e in #[actual,expected,expectedType] do clean "checked data" (← instantiateMVars e)
      logInfo m!"FEIT_EXACT_LITERAL_DATA {target}: {← instantiateMVars expected}"

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.OddDOriginalY0DualComponentWordsR69
    let ownPrivate := Lean.mkPrivateNameCore moduleName
    let y1 := Lean.mkPrivateNameCore `Feit.OddDOriginalY1NaturalInverterR67
    let y0 := Lean.mkPrivateNameCore `Feit.OddDOriginalY0RationalInverterR66
    let selected := #[
      (moduleName ++ `Index, false),
      (moduleName ++ `swapIndex, false),
      (ownPrivate (moduleName ++ `swap_block), true),
      (ownPrivate (moduleName ++ `swap_plane), true),
      (ownPrivate (moduleName ++ `swap_quadratic), true),
      (moduleName ++ `blockSwap, false),
      (ownPrivate (moduleName ++ `cliffConj), false),
      (ownPrivate (moduleName ++ `scalar_word), true),
      (ownPrivate (moduleName ++ `pair_word), true),
      (ownPrivate (moduleName ++ `plane_factor), true),
      (moduleName ++ `original_block_swap_spin_discrepancy, true),
      (y1 `Feit.OddDOriginalY1NaturalInverterR67.swapIndex, false),
      (y1 `Feit.OddDOriginalY1NaturalInverterR67.swap_det, true),
      (y1 `Feit.OddDOriginalY1NaturalInverterR67.reflection_word_apply, true),
      (y0 `Feit.OddDOriginalY0RationalInverterR66.hprime_commute_prod, true),
      (y0 `Feit.OddDOriginalY0RationalInverterR66.hprime_pair_square, true),
      (y0 `Feit.OddDOriginalY0RationalInverterR66.hprime_pair_commute, true),
      (y0 `Feit.OddDOriginalY0RationalInverterR66.even_word_square, true)]
    for (target,theoremKind) in selected do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
        throwError "Selected declaration kind differs: {target}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial selected declaration"
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected TYPE/VALUE"
      if theoremKind then
        unless (← isProp info.type) do throwError "Theorem does not have Prop TYPE"
      let axioms ← Lean.collectAxioms target
      for ax in axioms do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "Unexpected axiom {ax}"
      logInfo m!"FEIT_AXIOMS {target}: {axioms}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      for (label,e) in #[("TYPE",info.type),("VALUE",value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 150000 then throwError "Selected display exceeds150000 characters"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
    let info ← getConstInfo (moduleName ++ `original_block_swap_spin_discrepancy)
    let rec visit (fuel : Nat) (e : Expr) (domains lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Outer telescope bound128"
      | fuel+1 =>
        match e with
        | .forallE n t b bi =>
          logInfo m!"FEIT_ORIGINAL_DOMAIN {domains} {n} {reprStr bi}: {t}"
          withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (domains+1) lets
        | .letE n t v b nondep =>
          unless #[`W,`gNat,`S][lets]? == some n do throwError "Wrong SAME constructed let"
          logInfo m!"FEIT_ORIGINAL_CONTEXT {lets} {n}: {t} := {v}"
          withLetDecl n t v (nondep := nondep) fun x => visit fuel (b.instantiate1 x) domains (lets+1)
        | .mdata _ b => visit fuel b domains lets
        | _ =>
          unless lets == 3 && e.isAppOfArity ``Exists 2 do throwError "Wrong SAME-lift result shape"
          let pred := e.getAppArgs[1]!
          let .lam n t b bi := pred | throwError "Missing actual gSpin predicate"
          logInfo m!"FEIT_ORIGINAL_WITNESS {n}: {t}"
          withLocalDecl n bi t fun g => do
            let mut tail := b.instantiate1 g
            for ix in [:3] do
              unless tail.isAppOfArity ``And 2 do throwError "Missing exact discrepancy conjunct"
              logInfo m!"FEIT_ORIGINAL_RESULT {ix}: {tail.getAppArgs[0]!}"
              tail := tail.getAppArgs[1]!
            logInfo m!"FEIT_ORIGINAL_RESULT 3: {tail}"
            logInfo m!"FEIT_ORIGINAL_COUNTS domains={domains} contexts={lets} witnesses=1 clauses=4"
    visit 128 info.type 0 0

feit_assert_module_axioms Feit.OddDOriginalY0DualComponentWordsR69
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0DualComponentWordsR69.original_block_swap_spin_discrepancy

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.OddDOriginalY0DualComponentWordsR69 |
    throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
  let mut count : Nat := 0
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial owned declaration"
    match info with
    | .thmInfo _ | .defnInfo _ => pure ()
    | _ => throwError "Unexpected inventory kind"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory expression"
    logInfo m!"FEIT_INVENTORY {target}: {info.type}"
    logInfo m!"FEIT_INVENTORY_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    count := count+1
  unless count >= 11 do throwError "Missing authored inventory"
  logInfo m!"FEIT_INVENTORY_TOTAL {count}"

end Feit.Resume69OddDOriginalY0DualComponentWordsOwnR69
