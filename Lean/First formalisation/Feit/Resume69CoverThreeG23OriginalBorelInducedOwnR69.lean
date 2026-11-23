import Feit.AxiomGate
import Feit.CoverThreeG23OriginalBorelInducedR69

/-! Exact SAME-Borel induced character/cardinality/degree audit.
One complete-contract command at200k, no retry/partition implied.
All stored declarations are inventoried and displayed; positive raw-use scans
do not assert complete argument use or complete expression traversal. -/
open Lean Meta Elab Command
open Feit Feit.CoverThreeG23OriginalBorelSquareActionR69 Feit.CoverThreeG23OriginalBorelInertiaR69 Feit.CoverThreeG23OriginalBorelInducedR69
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
attribute [local instance] Feit.CoverThreeG23OriginalBorelSquareActionR69.prime13

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelInducedR69 | throwError "Missing owned module"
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

feit_assert_module_axioms Feit.CoverThreeG23OriginalBorelInducedR69

run_cmd do
  liftTermElabM do
    let checkType (target : Name) (theoremKind : Bool) (stx : Syntax) : Lean.Elab.Term.TermElabM Unit := do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => theoremKind | .defnInfo _ => !theoremKind | _ => false) do
        throwError "Wrong authored declaration kind {target}"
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
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"

    let privateName (n : Name) := Lean.mkPrivateNameCore
      `Feit.CoverThreeG23OriginalBorelInducedR69 (`Feit.CoverThreeG23OriginalBorelInducedR69 ++ n)
    let scalarName := privateName `actionScalar
    let specName := privateName `actionScalar_spec
    let mapName := privateName `scalarMap
    let scalarTerm : TSyntax `term := ⟨mkIdent scalarName⟩
    let mapTerm : TSyntax `term := ⟨mkIdent mapName⟩
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.borelFinite true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Finite (borel eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.upper_card true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Nat.card (upperRange eQ) = 13))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.upperAction false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), borel eQ →* MulAut (upperRange eQ)))
    checkType (privateName `normalConjugation_eq) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ), NormalInductionCriterion.normalConjugation (upperRange eQ) d = (upperAction eQ d).symm))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.upperAction_ker true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (upperAction eQ).ker = upperRange eQ))
    checkType scalarName false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (r : (upperAction eQ).range), F13))
    checkType specName true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (r : (upperAction eQ).range),
      $scalarTerm eQ r ∈ squareMultipliers ∧ ∀ x : F13,
        (r : MulAut (upperRange eQ)) (upperEquiv eQ (Multiplicative.ofAdd x)) =
          upperEquiv eQ (Multiplicative.ofAdd ($scalarTerm eQ r * x))))
    checkType mapName false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (upperAction eQ).range → {a : F13 // a ∈ squareMultipliers}))
    checkType (privateName `scalarMap_bijective) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Function.Bijective ($mapTerm eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.upperAction_range_card true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Nat.card (upperAction eQ).range = 6))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.upper_index true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (upperRange eQ).index = 6))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.borel_card true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Nat.card (borel eQ) = 78))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.mu false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), OrdinaryIrreducibleCharacter (borel eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.mu_character true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (mu eQ).character = inducedCharacterFunction (upperRange eQ) (upperCharacter eQ).character))
    checkType (privateName `inductionSummand_one) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ), inductionSummand (upperRange eQ) (upperCharacter eQ).character 1 d = 1))
    checkType `Feit.CoverThreeG23OriginalBorelInducedR69.mu_degree true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (mu eQ).degree = 6))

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
      `Feit.CoverThreeG23OriginalBorelInducedR69 (`Feit.CoverThreeG23OriginalBorelInducedR69 ++ n)
    let scalarName := privateName `actionScalar
    let specName := privateName `actionScalar_spec
    let scalarTerm : TSyntax `term := ⟨mkIdent scalarName⟩
    let specTerm : TSyntax `term := ⟨mkIdent specName⟩
    checkValue `Feit.CoverThreeG23OriginalBorelInducedR69.upperAction (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) => (MulAut.conjNormal : borel eQ →* MulAut (upperRange eQ))))
    checkValue scalarName (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (r : (upperAction eQ).range) =>
      ((upperEquiv eQ).symm ((r : MulAut (upperRange eQ)) (upperEquiv eQ (Multiplicative.ofAdd 1)))).toAdd))
    checkValue (privateName `scalarMap) (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (r : (upperAction eQ).range) =>
      (⟨$scalarTerm eQ r, ($specTerm eQ r).1⟩ : {a : F13 // a ∈ squareMultipliers})))
    checkValue `Feit.CoverThreeG23OriginalBorelInducedR69.mu (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) =>
      letI : Fintype (borel eQ) := Fintype.ofFinite (borel eQ)
      ordinaryInduced (upperRange eQ) (upperCharacter eQ) (outside_conjugate_separation eQ)))

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.CoverThreeG23OriginalBorelInducedR69.mu_degree
    forallTelescope info.type fun xs result => do
      unless xs.size == 3 do throwError "Expected Q/GroupQ/eQ only"
      for x in xs do
        let decl ← x.fvarId!.getDecl
        logInfo m!"FEIT_DOMAIN {decl.userName} {repr decl.binderInfo}: {decl.type}"
      let qDecl ← xs[0]!.fvarId!.getDecl
      let eDecl ← xs[2]!.fvarId!.getDecl
      unless qDecl.userName == `Q && eDecl.userName == `eQ do throwError "Wrong SAME original domains"
      unless result.isAppOfArity ``Eq 3 do throwError "Degree result is not equality"
      let expected ← mkAppM ``Feit.CoverThreeG23OriginalBorelInducedR69.mu #[xs[2]!]
      let degree ← mkAppM ``Feit.OrdinaryIrreducibleCharacter.degree #[expected]
      let expectedResult ← mkEq degree (mkNatLit 6)
      unless (← isDefEq result expectedResult) do throwError "Whole SAME-mu degree result differs"
      let result ← instantiateMVars result
      if result.hasSorry || result.hasSyntheticSorry || result.hasMVar || result.hasLooseBVars then throwError "Unclean open result"
      let lctx ← getLCtx
      if (result.find? fun e => match e with | .fvar id => !lctx.contains id | _ => false).isSome then throwError "Foreign result local"
      logInfo m!"FEIT_COUNTS foralls=3 requiredNames=2 lets=0"
      logInfo m!"FEIT_RESULT {result}"

-- Eleven raw owned roots,32768 charged pops each; no imported proof expansion.
-- These positive occurrence gates do not assert complete argument use.
run_cmd do
  let privateName (n : Name) := Lean.mkPrivateNameCore
    `Feit.CoverThreeG23OriginalBorelInducedR69 (`Feit.CoverThreeG23OriginalBorelInducedR69 ++ n)
  let requirements : Array (Name × Array Name) := #[
    (`Feit.CoverThreeG23OriginalBorelInducedR69.upper_card, #[`Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv, `Nat.card_congr, `Nat.card_zmod]),
    (privateName `normalConjugation_eq, #[`MulAut.conjNormal_symm_apply]),
    (`Feit.CoverThreeG23OriginalBorelInducedR69.upperAction_ker, #[`Feit.CoverThreeG23OriginalBorelInertiaR69.conjugate_eq_iff, `Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter_injective, privateName `normalConjugation_eq]),
    (privateName `actionScalar_spec, #[`Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_conjugates, `Feit.CoverThreeG23OriginalBorelSquareActionR69.square_iff_mem]),
    (privateName `scalarMap_bijective, #[`Feit.CoverThreeG23OriginalBorelSquareActionR69.multiplier_iff, privateName `actionScalar_spec]),
    (`Feit.CoverThreeG23OriginalBorelInducedR69.upperAction_range_card, #[`Nat.card_congr, privateName `scalarMap_bijective, `Feit.CoverThreeG23OriginalBorelSquareActionR69.squareMultipliers_card]),
    (`Feit.CoverThreeG23OriginalBorelInducedR69.upper_index, #[`Subgroup.index_ker, `Feit.CoverThreeG23OriginalBorelInducedR69.upperAction_ker]),
    (`Feit.CoverThreeG23OriginalBorelInducedR69.borel_card, #[`Subgroup.card_mul_index, `Feit.CoverThreeG23OriginalBorelInducedR69.upper_card, `Feit.CoverThreeG23OriginalBorelInducedR69.upper_index]),
    (`Feit.CoverThreeG23OriginalBorelInducedR69.mu, #[`Feit.ordinaryInduced, `Feit.CoverThreeG23OriginalBorelInertiaR69.outside_conjugate_separation]),
    (`Feit.CoverThreeG23OriginalBorelInducedR69.mu_character, #[`Feit.ordinaryInduced_character, `Feit.CoverThreeG23OriginalBorelInertiaR69.outside_conjugate_separation]),
    (`Feit.CoverThreeG23OriginalBorelInducedR69.mu_degree, #[`Feit.CoverThreeG23OriginalBorelInducedR69.mu_character, `Feit.CoverThreeG23OriginalBorelInducedR69.upper_card, `Feit.CoverThreeG23OriginalBorelInducedR69.borel_card, privateName `inductionSummand_one])]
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
