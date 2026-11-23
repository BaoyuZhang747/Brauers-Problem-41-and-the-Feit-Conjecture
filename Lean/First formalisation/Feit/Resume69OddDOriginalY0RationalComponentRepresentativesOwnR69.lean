import Feit.AxiomGate
import Feit.OddDOriginalY0RationalComponentRepresentativesR69

/-! Complete frozen SAME-model rational-component contracts. Expectations are
explicit propositions and data, never fetched from an audited theorem at runtime.
Rigid universe bijections, all declared domains, constructed maps, one SAME
geometric witness and fifteen result clauses are checked. Source and actual
output review remain necessary; bounded displays can contain omissions. -/
noncomputable section
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
open Lean Meta Elab Command Module
open scoped Classical BigOperators
namespace Feit.Resume69OddDOriginalY0RationalComponentRepresentativesOwnR69
open OddDOriginalY0DualComponentWordsR69

private def expectedPlaneSign {s c : ℕ} : Index s c → ℕ
  | .inr (_, true) => 1
  | _ => 0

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
      (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod)
    (b : H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true))))
    (p f : ℕ) [ExpChar K p] (hq : Odd (p ^ f))
    (σ : K →+* K) (hσ : ∀ u, σ u = u ^ (p ^ f))
    (σV : V →ₛₗ[σ] V) (hσB : ∀ i, σV (B i) = B i)
    (FqNat : SO →* SO)
    (hFqNat : ∀ t : SO, ∀ v : V,
      (FqNat t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (tNat : SO)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, true))) = B (.inr (j, false)))
    {D : Type*} [Group D] (pi : SO →* D)
    (hPiMinus : ∀ z : SO, (∀ v : V, (z : V ≃ₗ[K] V) v = -v) → pi z = 1)
    (x : ℕ),
    let W : SO := blockSwap B Q hQ SO hSO
    let kNat : SO := natural b
    let gNat : SO := natural bPrime * W
    let S : H := Tminus * (List.ofFn R).prod
    let r : ℕ := ((p ^ f - 1) / 2) % 2
    let F0Nat : SO →* SO := (MulAut.conj kNat ^ (s ^ 2 * r)).toMonoidHom.comp FqNat
    let FNat : SO →* SO := (MulAut.conj kNat ^ x).toMonoidHom.comp F0Nat
    let sDual : D := pi tNat
    ∀ (Fdual : D →* D) (hFDual : ∀ t : SO, pi (FNat t) = Fdual (pi t)),
    ∃ gSpin : H, natural gSpin = gNat ∧
      gSpin * Tminus * gSpin⁻¹ = (z : H) ^ c * Tplus ∧
      cliff (gSpin * (List.ofFn R).prod * gSpin⁻¹) =
        algebraMap K C ((-1 : K) ^ c) *
          (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod *
          cliff (List.ofFn R).prod ∧
      gSpin * S * gSpin⁻¹ = (z : H) ^ (s ^ 2) * (omega : H) * S ∧
      natural S = tNat ∧ (pi.comp natural) S = sDual ∧
      kNat ^ 2 = 1 ∧ Commute kNat gNat ∧ gNat ^ 2 = kNat ^ c ∧
      FNat kNat = kNat ∧ FNat gNat = gNat ∧
      Commute (pi kNat) sDual ∧ Commute (pi gNat) sDual ∧
      Fdual (pi kNat) = pi kNat ∧ Fdual (pi gNat) = pi gNat

private def expectedWord : Prop :=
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

private def expectedProjection : Prop :=
  ∀ {K V C H D : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H] [Group D]
    (s c : ℕ) (B : Basis (Index s c) K V)
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    (cliff : H →* C) (SO : Subgroup (V ≃ₗ[K] V)) (natural : H →* SO)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (T : H) (R : Fin c → H) (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)
    (hT : cliff T = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (tNat : SO)
    (hPlus : ∀ i, tNat.val (B (.inl (i, false))) = B (.inl (i, false)))
    (hMinus : ∀ i, tNat.val (B (.inl (i, true))) = -B (.inl (i, true)))
    (hE : ∀ j, tNat.val (B (.inr (j, false))) = -B (.inr (j, true)))
    (hJ : ∀ j, tNat.val (B (.inr (j, true))) = B (.inr (j, false)))
    (pi : SO →* D) (piSC : H →* D) (hSquarePi : pi.comp natural = piSC)
    (sDual : D) (hParameter : pi tNat = sDual),
    natural (T * (List.ofFn R).prod) = tNat ∧
    piSC (T * (List.ofFn R).prod) = sDual

private def expectedFixed : Prop :=
  ∀ {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : Basis I K V) (SO : Subgroup (V ≃ₗ[K] V))
    (σ : K →+* K) (σV : V →ₛₗ[σ] V) (hB : ∀ i, σV (B i) = B i)
    (Fq : SO →* SO)
    (hFq : ∀ t : SO, ∀ v : V, (Fq t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (t : SO) (e : I → I) (n : I → ℕ)
    (ht : ∀ i, (t : V ≃ₗ[K] V) (B i) = ((-1 : K) ^ n i) • B (e i)),
    Fq t = t

private def expectedConj : Prop :=
  ∀ {G : Type*} [Group G] (k t : G) (hkt : Commute k t) (n : ℕ),
    (MulAut.conj k ^ n) t = t

private def expectedSwapBlock : Prop :=
  ∀ {s c : ℕ} (i : Fin (2 * s ^ 2)) (b : Bool),
    swapIndex s c (.inl (i, b)) = .inl (i, !b)

private def expectedSwapPlane : Prop :=
  ∀ {s c : ℕ} (j : Fin c) (b : Bool),
    swapIndex s c (.inr (j, b)) = .inr (j, b)

private def expectedReflection : Prop :=
  ∀ {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq I]
    (B : Basis I K V) (r : I → V ≃ₗ[K] V)
    (h : ∀ i j, r i (B j) = ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (L : List I) (j : I),
    (L.map r).prod (B j) =
      ((-1 : K) ^ ((L.map (fun i => if i = j then 1 else 0)).sum)) • B j


run_cmd do
  liftTermElabM do
    let moduleName := `Feit.OddDOriginalY0RationalComponentRepresentativesR69
    let y1 := Lean.mkPrivateNameCore `Feit.OddDOriginalY1NaturalInverterR67
    let ownPrivate := Lean.mkPrivateNameCore moduleName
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
        (moduleName ++ `original_y0_rational_component_representatives, ``expectedMain),
        (``OddDOriginalY0DualComponentWordsR69.original_block_swap_spin_discrepancy, ``expectedWord),
        (``OddDOriginalY0OrderedSpinProjectionR69.original_ordered_spin_projection, ``expectedProjection),
        (ownPrivate (moduleName ++ `fixed_signed_basis), ``expectedFixed),
        (ownPrivate (moduleName ++ `conj_pow_fixed), ``expectedConj),
        (ownPrivate (moduleName ++ `swap_block), ``expectedSwapBlock),
        (ownPrivate (moduleName ++ `swap_plane), ``expectedSwapPlane),
        (y1 `Feit.OddDOriginalY1NaturalInverterR67.reflection_word_apply, ``expectedReflection)] do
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
        (ownPrivate (moduleName ++ `planeSign), ``expectedPlaneSign)] do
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
    let moduleName := `Feit.OddDOriginalY0RationalComponentRepresentativesR69
    let ownPrivate := Lean.mkPrivateNameCore moduleName
    let y1 := Lean.mkPrivateNameCore `Feit.OddDOriginalY1NaturalInverterR67
    let selected := #[
      (ownPrivate (moduleName ++ `planeSign), false),
      (ownPrivate (moduleName ++ `swap_block), true),
      (ownPrivate (moduleName ++ `swap_plane), true),
      (ownPrivate (moduleName ++ `fixed_signed_basis), true),
      (ownPrivate (moduleName ++ `conj_pow_fixed), true),
      (moduleName ++ `original_y0_rational_component_representatives, true),
      (``OddDOriginalY0DualComponentWordsR69.original_block_swap_spin_discrepancy, true),
      (``OddDOriginalY0OrderedSpinProjectionR69.original_ordered_spin_projection, true),
      (y1 `Feit.OddDOriginalY1NaturalInverterR67.reflection_word_apply, true)]
    for (target,theoremKind) in selected do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
        throwError "Selected declaration kind differs: {target}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial selected declaration"
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected TYPE/VALUE"
      Meta.check info.type
      Meta.check value
      unless (← isDefEq (← inferType value) info.type) do throwError "Stored VALUE TYPE differs"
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
    let info ← getConstInfo (moduleName ++ `original_y0_rational_component_representatives)
    let rec visit (fuel : Nat) (e : Expr) (domains lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Outer telescope bound128"
      | fuel+1 =>
        match e with
        | .forallE n t b bi =>
          logInfo m!"FEIT_ORIGINAL_DOMAIN {domains} {n} {reprStr bi}: {t}"
          withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (domains+1) lets
        | .letE n t v b nondep =>
          unless #[`W,`kNat,`gNat,`S,`r,`F0Nat,`FNat,`sDual][lets]? == some n do throwError "Wrong SAME constructed let"
          logInfo m!"FEIT_ORIGINAL_CONTEXT {lets} {n}: {t} := {v}"
          withLetDecl n t v (nondep := nondep) fun x => visit fuel (b.instantiate1 x) domains (lets+1)
        | .mdata _ b => visit fuel b domains lets
        | _ =>
          unless lets == 8 && e.isAppOfArity ``Exists 2 do throwError "Wrong SAME-lift result shape"
          let pred := e.getAppArgs[1]!
          let .lam n t b bi := pred | throwError "Missing actual gSpin predicate"
          logInfo m!"FEIT_ORIGINAL_WITNESS {n}: {t}"
          withLocalDecl n bi t fun g => do
            let mut tail := b.instantiate1 g
            for ix in [:14] do
              unless tail.isAppOfArity ``And 2 do throwError "Missing exact discrepancy conjunct"
              logInfo m!"FEIT_ORIGINAL_RESULT {ix}: {tail.getAppArgs[0]!}"
              tail := tail.getAppArgs[1]!
            logInfo m!"FEIT_ORIGINAL_RESULT 14: {tail}"
            logInfo m!"FEIT_ORIGINAL_COUNTS domains={domains} contexts={lets} witnesses=1 clauses=15"
    visit 128 info.type 0 0

feit_assert_module_axioms Feit.OddDOriginalY0RationalComponentRepresentativesR69
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0RationalComponentRepresentativesR69.original_y0_rational_component_representatives

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.OddDOriginalY0RationalComponentRepresentativesR69 |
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
  unless count >= 6 do throwError "Missing authored inventory"
  logInfo m!"FEIT_INVENTORY_TOTAL {count}"

end Feit.Resume69OddDOriginalY0RationalComponentRepresentativesOwnR69
