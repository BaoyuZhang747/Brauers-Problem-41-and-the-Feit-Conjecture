import Feit.AxiomGate
import Feit.CoverThreeG23OriginalBorelInertiaR69

/-! Exact original upper subgroup/standard character/inertia audit.
One complete-contract command at200k, no retry/partition implied.
All stored declarations are inventoried and displayed; positive raw-use scans
do not assert complete argument use or complete expression traversal. -/
open Lean Meta Elab Command
open Feit Feit.CoverThreeG23OriginalBorelSquareActionR69 Feit.CoverThreeG23OriginalBorelInertiaR69
open scoped MatrixGroups
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
attribute [local instance] Feit.CoverThreeG23OriginalBorelSquareActionR69.prime13

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelInertiaR69 | throwError "Missing owned module"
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

feit_assert_module_axioms Feit.CoverThreeG23OriginalBorelInertiaR69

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
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.lambda13 false (← `(term| Multiplicative F13 →* ℂˣ))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.lambda13_value true (← `(term| ∀ x : Multiplicative F13, (lambda13 x : ℂ) = FiniteAdditiveCharacterFieldR2.root 13 ^ x.toAdd.val))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.lambda13_injective true (← `(term| Function.Injective lambda13))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperRange false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Subgroup (borel eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Multiplicative F13 ≃* upperRange eQ))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv._proof_2 true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Function.Bijective (unipotent eQ).rangeRestrict))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv_val true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (x : Multiplicative F13), (upperEquiv eQ x : borel eQ) = unipotent eQ x))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperRange_normal true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (upperRange eQ).Normal))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperLinear false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), upperRange eQ →* ℂˣ))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperLinear_value true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (x : Multiplicative F13), upperLinear eQ (upperEquiv eQ x) = lambda13 x))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperLinear_injective true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Function.Injective (upperLinear eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter false (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), OrdinaryIrreducibleCharacter (upperRange eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter_degree true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), (upperCharacter eQ).degree = 1))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter_value true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (x : Multiplicative F13), (upperCharacter eQ).character (upperEquiv eQ x) = FiniteAdditiveCharacterFieldR2.root 13 ^ x.toAdd.val))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter_injective true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Function.Injective (upperCharacter eQ).character))
    checkType (Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInertiaR69 `Feit.CoverThreeG23OriginalBorelInertiaR69.diagonal_eq_one_of_square) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (t : F13) (ht : t ≠ 0) (hsq : t ^ 2 = 1), diagonalElement eQ t ht = 1))
    checkType (Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInertiaR69 `Feit.CoverThreeG23OriginalBorelInertiaR69.centralizes_one_mem) true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ), (d * unipotent eQ (Multiplicative.ofAdd 1) * d⁻¹ = unipotent eQ (Multiplicative.ofAdd 1)) → d ∈ upperRange eQ))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.conjugate_eq_iff true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ), (NormalInductionCriterion.conjugate (upperRange eQ) (upperCharacter eQ) d).character = (upperCharacter eQ).character ↔ d ∈ upperRange eQ))
    checkType `Feit.CoverThreeG23OriginalBorelInertiaR69.outside_conjugate_separation true (← `(term| ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), ∀ d : borel eQ, d ∉ upperRange eQ → ¬ ((NormalInductionCriterion.conjugate (upperRange eQ) (upperCharacter eQ) d).character = (upperCharacter eQ).character)))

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
    checkValue `Feit.CoverThreeG23OriginalBorelInertiaR69.lambda13 (← `(term| (FiniteAdditiveCharacterFieldR2.linearCharacter 13 (LinearMap.id : F13 →ₗ[F13] F13))))
    checkValue `Feit.CoverThreeG23OriginalBorelInertiaR69.upperRange (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) => (unipotent eQ).range))
    checkValue `Feit.CoverThreeG23OriginalBorelInertiaR69.upperLinear (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) => lambda13.comp (upperEquiv eQ).symm.toMonoidHom))
    checkValue `Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) => OrdinaryIrreducibleCharacter.ofLinearCharacter (upperLinear eQ)))

run_cmd do
  liftTermElabM do
    let cleanOpen (e : Expr) : MetaM Unit := do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasLooseBVars then throwError "Unclean open contract"
      let lctx ← getLCtx
      if (e.find? fun sub => match sub with | .fvar id => !lctx.contains id | _ => false).isSome then
        throwError "Foreign local in contract"
    let rec visit (fuel count : Nat) (names : Array Name) (e : Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Inertia telescope bound exceeded"
      | fuel+1 =>
        cleanOpen e
        match e with
        | .forallE n domain body bi =>
          logInfo m!"FEIT_DOMAIN {count} {n} {repr bi}: {domain}"
          withLocalDecl n bi domain fun x => visit fuel (count+1) (names.push n) (body.instantiate1 x)
        | .mdata _ body => visit fuel count names body
        | .letE .. => throwError "Unexpected inertia context let"
        | _ =>
          unless count == 4 && e.isAppOfArity ``Iff 2 do throwError "Expected exact four-domain inertia iff"
          for n in #[`Q,`eQ,`d] do
            unless names.contains n do throwError "Missing original named domain"
          logInfo m!"FEIT_COUNTS foralls={count} requiredNames=3 lets=0"
          logInfo m!"FEIT_RESULT_LEFT {e.getAppArgs[0]!}"
          logInfo m!"FEIT_RESULT_RIGHT {e.getAppArgs[1]!}"
    let info ← getConstInfo `Feit.CoverThreeG23OriginalBorelInertiaR69.conjugate_eq_iff
    visit 16 0 #[] info.type

-- Only raw stored VALUEs are traversed, without unfolding imported proofs.
run_cmd do
  let requirements : Array (Name × Array Name) := #[
    (`Feit.CoverThreeG23OriginalBorelInertiaR69.lambda13_injective, #[`Feit.FiniteAdditiveCharacterFieldR2.root_primitive, `IsPrimitiveRoot.pow_inj]),
    (`Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv, #[`Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv._proof_2]),
    (`Feit.CoverThreeG23OriginalBorelInertiaR69.upperRange_normal, #[`Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_conjugates]),
    (`Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter, #[`Feit.OrdinaryIrreducibleCharacter.ofLinearCharacter]),
    ((Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInertiaR69 `Feit.CoverThreeG23OriginalBorelInertiaR69.diagonal_eq_one_of_square), #[`Matrix.SpecialLinearGroup.mem_center_iff]),
    ((Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInertiaR69 `Feit.CoverThreeG23OriginalBorelInertiaR69.centralizes_one_mem), #[`Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_factorization, `Feit.CoverThreeG23OriginalBorelSquareActionR69.diagonal_conjugates, (Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInertiaR69 `Feit.CoverThreeG23OriginalBorelInertiaR69.diagonal_eq_one_of_square)]),
    (`Feit.CoverThreeG23OriginalBorelInertiaR69.conjugate_eq_iff, #[`Feit.CoverThreeG23OriginalBorelInertiaR69.upperCharacter_injective, (Lean.mkPrivateNameCore `Feit.CoverThreeG23OriginalBorelInertiaR69 `Feit.CoverThreeG23OriginalBorelInertiaR69.centralizes_one_mem)]),
    (`Feit.CoverThreeG23OriginalBorelInertiaR69.outside_conjugate_separation, #[`Feit.CoverThreeG23OriginalBorelInertiaR69.conjugate_eq_iff])]
  -- Eight original groups retain65536 charged pops each. Only the observed
  -- upperEquiv group contains two owned roots, sharing that single allowance.
  for (target,required) in requirements do
    let roots := if target == `Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv then
      #[(target,required),
        (`Feit.CoverThreeG23OriginalBorelInertiaR69.upperEquiv._proof_2,
          #[`Feit.CoverThreeG23OriginalBorelSquareActionR69.unipotent_injective,
            `MonoidHom.rangeRestrict_surjective])]
      else #[(target,required)]
    let mut remaining : Nat := 65536
    for (target,required) in roots do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing raw root"
      let mut pending := [value]
      let mut visited : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut count : Nat := 0
      for _ in [:remaining] do
        if found.size == required.size then break
        match pending with
        | [] => break
        | e :: rest =>
          pending := rest
          count := count+1
          remaining := remaining-1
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
