import Feit.AxiomGate
import Feit.CoverThreeG23OriginalBorelPeriodR69

/-! Exact SAME-mu value/period/field audit. All authored complete contracts,
three literal data values, cached scalar contracts and the rigid-universe
field consumer are checked. Every stored declaration is displayed. Positive
raw occurrence scans retain finite bounds and do not expand imported proofs.
No automatic partition, effort increase or retry is authorized. -/
open Lean Meta Elab Command
open Feit Feit.CoverThreeG23OriginalBorelSquareActionR69
open Feit.CoverThreeG23OriginalBorelInertiaR69
open Feit.CoverThreeG23OriginalBorelInducedR69
open Feit.CoverThreeG23OriginalBorelPeriodR69
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
universe auditGroup
attribute [local instance] Feit.CoverThreeG23OriginalBorelSquareActionR69.prime13

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelPeriodR69 | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
  let mut count : Nat := 0
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial owned declaration"
    let some value := info.value? (allowOpaque := true) | throwError "Missing owned VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean owned expression {target}"
    logInfo m!"FEIT_FLAGS {target} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_TYPE {target}: {info.type}"
    logInfo m!"FEIT_AXIOMS {target}: {← Lean.collectAxioms target}"
    withScope (fun scope => {scope with opts := scope.opts.setBool `pp.proofs true}) do
      logInfo m!"FEIT_VALUE {target}: {value}"
    logInfo m!"FEIT_INVENTORY {target} all10False=true"
    count := count+1
  logInfo m!"FEIT_INVENTORY_COUNT {count}"

feit_assert_module_axioms Feit.CoverThreeG23OriginalBorelPeriodR69

run_cmd do
  liftTermElabM do
    let checkType (target : Name) (theoremKind : Bool) (stx : Syntax) : Lean.Elab.Term.TermElabM Unit := do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
        throwError "Wrong authored declaration kind {target}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial selected declaration"
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected stored expression"
      unless info.levelParams.isEmpty do throwError "Unexpected owned universe"
      let expected ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar || expected.hasFVar || expected.hasLooseBVars then
        throwError "Unclean expected TYPE"
      unless (← isDefEq info.type expected) do throwError "Complete TYPE differs {target}"
      if theoremKind then
        unless (← isDefEq (← inferType expected) (mkSort .zero)) do throwError "Theorem TYPE is not Prop"
      for e in #[(← instantiateMVars expected),(← instantiateMVars info.type)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean compared TYPE"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}: {info.type}"
      logInfo m!"FEIT_SELECTED_FLAGS {target} all10False=true safe=true partial=false"

    let privateName (n : Name) := Lean.mkPrivateNameCore
      `Feit.CoverThreeG23OriginalBorelPeriodR69 (`Feit.CoverThreeG23OriginalBorelPeriodR69 ++ n)
    let parentPrivate (n : Name) := Lean.mkPrivateNameCore
      `Feit.CoverThreeG23OriginalBorelInducedR69 (`Feit.CoverThreeG23OriginalBorelInducedR69 ++ n)
    let periodTerm : TSyntax `term := ⟨mkIdent (privateName `periodAt)⟩
    let nonsquareTerm : TSyntax `term := ⟨mkIdent (privateName `nonsquareMultipliers)⟩
    let scalarTerm : TSyntax `term := ⟨mkIdent (parentPrivate `actionScalar)⟩
    let mapTerm : TSyntax `term := ⟨mkIdent (parentPrivate `scalarMap)⟩
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.period13 false (← `(term| ℂ))
    checkType (privateName `periodAt) false (← `(term| F13 → ℂ))
    checkType (privateName `nonsquareMultipliers) false (← `(term| Finset F13))
    checkType (privateName `square_image) true (← `(term| ∀ x : F13, x ∈ squareMultipliers → squareMultipliers.image (fun a => a * x) = squareMultipliers))
    checkType (privateName `nonsquare_image) true (← `(term| ∀ x : F13, x ≠ 0 → x ∉ squareMultipliers → squareMultipliers.image (fun a => a * x) = $nonsquareTerm))
    checkType (privateName `complementary_period) true (← `(term| (∑ a ∈ $nonsquareTerm, FiniteAdditiveCharacterFieldR2.root 13 ^ a.val) = -1 - period13))
    checkType (privateName `periodAt_zero) true (← `(term| $periodTerm 0 = 6))
    checkType (privateName `periodAt_square) true (← `(term| ∀ (x : F13) (hx : x ≠ 0) (hs : x ∈ squareMultipliers), $periodTerm x = period13))
    checkType (privateName `periodAt_nonsquare) true (← `(term| ∀ (x : F13) (hx : x ≠ 0) (hs : x ∉ squareMultipliers), $periodTerm x = -1 - period13))
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_off_upper true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ) (hd : d ∉ upperRange eQ), (mu eQ).character d = 0))
    checkType (privateName `action_fibre_sum) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (F : (upperAction eQ).range → ℂ),
      letI : Fintype (borel eQ) := Fintype.ofFinite _
      letI : Finite (upperAction eQ).range := Finite.of_surjective (upperAction eQ).rangeRestrict
        (MonoidHom.rangeRestrict_surjective (upperAction eQ))
      letI : Fintype (upperAction eQ).range := Fintype.ofFinite _
      (∑ d : borel eQ, F ((upperAction eQ).rangeRestrict d)) = 13 * ∑ r : (upperAction eQ).range, F r))
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_upper_value true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (x : F13), (mu eQ).character (unipotent eQ (Multiplicative.ofAdd x)) = ∑ a ∈ squareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val))
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_values true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ), (mu eQ).character d = 6 ∨ (mu eQ).character d = 0 ∨ (mu eQ).character d = period13 ∨ (mu eQ).character d = -1 - period13))
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_period_attained true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (mu eQ).character (unipotent eQ (Multiplicative.ofAdd 1)) = period13))
    checkType (privateName `root_pow_mod) true (← `(term| ∀ n : ℕ, FiniteAdditiveCharacterFieldR2.root 13 ^ n = FiniteAdditiveCharacterFieldR2.root 13 ^ (n % 13)))
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.square_sum_eq_twice_period true (← `(term| (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) = 2 * period13))
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.period13_gauss true (← `(term| ∀ (hGauss13 : (1 / 2 : ℂ) * (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) = ((Real.sqrt 13 : ℂ) - 1) / 2), 2 * period13 + 1 = (Real.sqrt 13 : ℂ)))
    checkType `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_field true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (hGauss13 : (1 / 2 : ℂ) * (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) = ((Real.sqrt 13 : ℂ) - 1) / 2), (mu eQ).field = IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}))
    checkType (parentPrivate `actionScalar) false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (r : (upperAction eQ).range), F13))
    checkType (parentPrivate `actionScalar_spec) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (r : (upperAction eQ).range), $scalarTerm eQ r ∈ squareMultipliers ∧ ∀ x : F13, (r : MulAut (upperRange eQ)) (upperEquiv eQ (Multiplicative.ofAdd x)) = upperEquiv eQ (Multiplicative.ofAdd ($scalarTerm eQ r * x))))
    checkType (parentPrivate `scalarMap) false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (upperAction eQ).range → {a : F13 // a ∈ squareMultipliers}))
    checkType (parentPrivate `scalarMap_bijective) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Function.Bijective ($mapTerm eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.mu_character true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (mu eQ).character = inducedCharacterFunction (upperRange eQ) (upperCharacter eQ).character))

run_cmd do
  liftTermElabM do
    let checkValue (target : Name) (stx : Syntax) : Lean.Elab.Term.TermElabM Unit := do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing coordinate VALUE"
      let expected ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar || expected.hasFVar || expected.hasLooseBVars then
        throwError "Unclean expected coordinate"
      unless (← isDefEq value expected) do throwError "Literal coordinate differs {target}"
      let expectedType ← inferType expected
      unless (← isDefEq expectedType info.type) do throwError "Coordinate TYPE differs"
      for e in #[(← instantiateMVars expected),(← instantiateMVars expectedType)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean compared coordinate"
      logInfo m!"FEIT_EXACT_COORDINATE_PASS {target}"

    let privateName (n : Name) := Lean.mkPrivateNameCore
      `Feit.CoverThreeG23OriginalBorelPeriodR69 (`Feit.CoverThreeG23OriginalBorelPeriodR69 ++ n)
    checkValue `Feit.CoverThreeG23OriginalBorelPeriodR69.period13 (← `(term| ∑ a ∈ squareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ a.val))
    checkValue (privateName `periodAt) (← `(term| fun x : F13 => ∑ a ∈ squareMultipliers, FiniteAdditiveCharacterFieldR2.root 13 ^ (a * x).val))
    checkValue (privateName `nonsquareMultipliers) (← `(term| ({2,5,6,7,8,11} : Finset F13)))

-- Full generic field-consumer TYPE at one independent rigid universe.
run_cmd do
  liftTermElabM do
    let rigidGroup : TSyntax `level := ⟨mkIdent `auditGroup⟩
    unless (← Lean.Elab.Term.getLevelNames).contains `auditGroup do
      throwError "Missing independent rigid group universe"
    let target := `Feit.CoverThreeG23BorelR35.period_value_field
    let info ← getConstInfo target
    unless (match info with | .thmInfo _ => true | _ => false) do
      throwError "Field provider is not an ordinary theorem"
    unless info.levelParams.length == 1 do throwError "Field provider universe count differs"
    let some value := info.value? (allowOpaque := true) | throwError "Missing cached VALUE"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached provider"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean cached provider"
    let actual := info.type.instantiateLevelParams info.levelParams [.param `auditGroup]
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {B : Type $rigidGroup} [Group B] (mu : OrdinaryIrreducibleCharacter B) (t r : ℂ)
        (hperiod : 2*t+1=r)
        (hvalues : ∀ b, mu.character b=6 ∨ mu.character b=0 ∨ mu.character b=t ∨ mu.character b= -1-t)
        (hattained : ∃ b, mu.character b=t),
        mu.field = IntermediateField.adjoin ℚ {r})) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    unless (← isDefEq actual expected) do throwError "Complete cached field TYPE differs"
    for e in #[(← instantiateMVars actual),(← instantiateMVars expected)] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean compared field provider TYPE"
    logInfo m!"FEIT_CACHED_COMPLETE_TYPE_PASS {target}: {actual}"
    logInfo m!"FEIT_CACHED_FLAGS {target} all10False=true safe=true partial=false"

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_field
    forallTelescope info.type fun xs result => do
      unless xs.size == 4 do throwError "Expected Q/GroupQ/eQ/literalGauss only"
      for x in xs do
        let decl ← x.fvarId!.getDecl
        logInfo m!"FEIT_DOMAIN {decl.userName} {repr decl.binderInfo}: {decl.type}"
      let qDecl ← xs[0]!.fvarId!.getDecl
      let eDecl ← xs[2]!.fvarId!.getDecl
      let gDecl ← xs[3]!.fvarId!.getDecl
      unless qDecl.userName == `Q && eDecl.userName == `eQ && gDecl.userName == `hGauss13 do
        throwError "Wrong SAME original/scalar-reference domains"
      unless result.isAppOfArity ``Eq 3 do throwError "Field result is not equality"
      let result ← instantiateMVars result
      if result.hasSorry || result.hasSyntheticSorry || result.hasMVar || result.hasLooseBVars then
        throwError "Unclean open result"
      let lctx ← getLCtx
      if (result.find? fun e => match e with | .fvar id => !lctx.contains id | _ => false).isSome then
        throwError "Foreign result local"
      logInfo m!"FEIT_COUNTS foralls=4 requiredNames=3 lets=0"
      logInfo m!"FEIT_RESULT {result}"

-- Eleven owned roots,32768 charged pops each,360448 maximum total.
-- Positive constant occurrences only; no imported body expansion.
run_cmd do
  let privateName (n : Name) := Lean.mkPrivateNameCore
    `Feit.CoverThreeG23OriginalBorelPeriodR69 (`Feit.CoverThreeG23OriginalBorelPeriodR69 ++ n)
  let parentPrivate (n : Name) := Lean.mkPrivateNameCore
    `Feit.CoverThreeG23OriginalBorelInducedR69 (`Feit.CoverThreeG23OriginalBorelInducedR69 ++ n)
  let requirements : Array (Name × Array Name) := #[
    ((privateName `complementary_period), #[`AddChar.sum_eq_zero_of_ne_one, `Feit.FiniteAdditiveCharacterFieldR2.root_primitive]),
    ((privateName `periodAt_square), #[(privateName `square_image), `Finset.sum_image]),
    ((privateName `periodAt_nonsquare), #[(privateName `nonsquare_image), (privateName `complementary_period), `Finset.sum_image]),
    (`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_off_upper, #[`Feit.CoverThreeG23OriginalBorelInducedR69.mu_character, `Feit.NormalInductionCriterion.induced_off_normal]),
    ((privateName `action_fibre_sum), #[`Feit.CoverThreeG23OriginalBorelInducedR69.upper_card, `Feit.CoverThreeG23OriginalBorelInducedR69.upperAction_ker, `MonoidHom.fiberEquivKerOfSurjective, `Fintype.sum_fiberwise']),
    (`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_upper_value, #[`Feit.CoverThreeG23OriginalBorelInducedR69.mu_character, `Feit.NormalInductionCriterion.induced_restriction, (privateName `action_fibre_sum), (parentPrivate `scalarMap), (parentPrivate `scalarMap_bijective), (parentPrivate `actionScalar_spec), `Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter_value]),
    (`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_values, #[(privateName `periodAt_zero), (privateName `periodAt_square), (privateName `periodAt_nonsquare), `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_off_upper, `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_upper_value]),
    (`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_period_attained, #[`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_upper_value]),
    (`Feit.CoverThreeG23OriginalBorelPeriodR69.square_sum_eq_twice_period, #[(privateName `root_pow_mod)]),
    (`Feit.CoverThreeG23OriginalBorelPeriodR69.period13_gauss, #[`Feit.CoverThreeG23OriginalBorelPeriodR69.square_sum_eq_twice_period]),
    (`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_field, #[`Feit.CoverThreeG23BorelR35.period_value_field, `Feit.CoverThreeG23OriginalBorelPeriodR69.period13_gauss, `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_values, `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_period_attained])]
  for (target,required) in requirements do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing raw owned root"
    let mut pending := [value]
    let mut visited : Std.HashSet ExprStructEq := {}
    let mut found : Array Name := #[]
    let mut count : Nat := 0
    for _ in [:32768] do
      if found.size == required.size then break
      match pending with
      | [] => break
      | e :: rest =>
        pending := rest
        count := count+1
        let key : ExprStructEq := ⟨e⟩
        if visited.contains key then continue
        visited := visited.insert key
        for provider in required do
          if e.isConstOf provider && !found.contains provider then found := found.push provider
        match e with
        | .app f a => pending := f :: a :: pending
        | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
        | .letE _ t v b _ => pending := v :: b :: t :: pending
        | .mdata _ b | .proj _ _ b => pending := b :: pending
        | _ => pure ()
    for provider in required do
      unless found.contains provider do throwError "Required edge absent-or-cut {target}->{provider}"
    logInfo m!"FEIT_PROVIDER_PASS {target} found={found} rawPops={count} pending={pending.length} positiveOnly=true"
