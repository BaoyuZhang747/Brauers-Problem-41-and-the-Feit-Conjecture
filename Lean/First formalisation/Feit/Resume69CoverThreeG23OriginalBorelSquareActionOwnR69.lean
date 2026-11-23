import Feit.AxiomGate
import Feit.CoverThreeG23OriginalBorelSquareActionR69

/-! Independent complete contracts and literal original coordinates.
No proof-derived expected propositions or unfolding imported proof values.
Raw provider checks are positive evidence; all actual displays remain reviewable. -/
open Lean Meta Elab Command
open Feit Feit.CoverThreeG23OriginalBorelSquareActionR69
open scoped MatrixGroups
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
universe auditField

attribute [local instance] Feit.CoverThreeG23OriginalBorelSquareActionR69.prime13

-- Every owned stored declaration, including all data and arithmetic bodies.
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelSquareActionR69
    | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
  let mut count : Nat := 0
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial owned declaration"
    let some value := info.value? (allowOpaque := true) | throwError "Missing owned VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean owned expression {target}"
    logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_TYPE {target}: {info.type}"
    logInfo m!"FEIT_AXIOMS {target}: {← Lean.collectAxioms target}"
    withScope (fun scope => {scope with opts := scope.opts.setBool `pp.proofs true}) do
      logInfo m!"FEIT_VALUE {target}: {value}"
    logInfo m!"FEIT_INVENTORY {target} allTypeAndValueFlagsFalse=true"
    count := count+1
  logInfo m!"FEIT_INVENTORY_COUNT {count}"

feit_assert_module_axioms Feit.CoverThreeG23OriginalBorelSquareActionR69

run_cmd do
  liftTermElabM do
    let checkType (target : Name) (stx : Syntax) : Lean.Elab.Term.TermElabM Unit := do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => true | _ => false) do
        throwError "Expected ordinary theorem {target}"
      unless info.levelParams.isEmpty do throwError "Unexpected owned theorem universe"
      let expected ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
          expected.hasFVar || expected.hasLooseBVars then throwError "Unclean expected TYPE"
      unless (← isDefEq info.type expected) do throwError "Complete TYPE differs {target}"
      let sort ← inferType expected
      unless (← isDefEq sort (mkSort .zero)) do throwError "Expected theorem is not Prop"
      for e in #[(← instantiateMVars expected),(← instantiateMVars info.type),(← instantiateMVars sort)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison TYPE {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.original_borel_product_square_action (← `(term|
      ∀ {N A Q T : Type} [Group N] [Group A] [Group Q] [Group T]
        (pi : N →* A) (hpi : Function.Surjective pi)
        (hker : pi.ker = Subgroup.center N) (hcardZ : Nat.card (Subgroup.center N) = 3)
        (j : Q →* A) (hj : Function.Injective j) (C : UniversalPerfectCentralCover T Q)
        (hcardC : Nat.card C.projection.ker = 2) (eQ : Q ≃* PSL13),
        let D := borel eQ
        let H := (D.map j).comap pi
        ∃ (s : Q →* N) (hZ : Subgroup.center N ≤ H)
          (hD : ∀ b : D, s (b : Q) ∈ H) (e : H ≃* Subgroup.center N × D),
          (∀ u, pi (s u) = j u) ∧ Function.Injective s ∧
          (∀ z : Subgroup.center N, e ⟨z, hZ z.property⟩ = (z, 1)) ∧
          (∀ b : D, e ⟨s (b : Q), hD b⟩ = (1, b)) ∧
          (∀ (z : Subgroup.center N) (b : D), (e.symm (z, b) : N) = (z : N) * s (b : Q)) ∧
          Function.Injective (unipotent eQ) ∧
          (∀ d : D, ∃ (t : F13) (ht : t ≠ 0) (x : F13),
            d = diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x)) ∧
          (∀ (t : F13) (ht : t ≠ 0) (x : F13),
            diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x) *
              (diagonalElement eQ t ht)⁻¹ = unipotent eQ (Multiplicative.ofAdd (t ^ 2 * x))) ∧
          (∀ a : F13, (∃ d : D, ∀ x : F13,
            d * unipotent eQ (Multiplicative.ofAdd x) * d⁻¹ =
              unipotent eQ (Multiplicative.ofAdd (a * x))) ↔ a ∈ squareMultipliers) ∧
          squareMultipliers.card = 6))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_eq_nested_map (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), borel eQ = (upperBorel.map quotientMap).map eQ.symm.toMonoidHom))

-- Independent remaining contracts retain the same checker and default command budget.
run_cmd do
  liftTermElabM do
    let checkType (target : Name) (stx : Syntax) : Lean.Elab.Term.TermElabM Unit := do
      let info ← getConstInfo target
      unless (match info with | .thmInfo _ => true | _ => false) do
        throwError "Expected ordinary theorem {target}"
      unless info.levelParams.isEmpty do throwError "Unexpected owned theorem universe"
      let expected ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
          expected.hasFVar || expected.hasLooseBVars then throwError "Unclean expected TYPE"
      unless (← isDefEq info.type expected) do throwError "Complete TYPE differs {target}"
      let sort ← inferType expected
      unless (← isDefEq sort (mkSort .zero)) do throwError "Expected theorem is not Prop"
      for e in #[(← instantiateMVars expected),(← instantiateMVars info.type),(← instantiateMVars sort)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison TYPE {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.unipotent_val (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (x : Multiplicative F13), (unipotent eQ x : Q) = coordinateMap eQ (SL2BruhatCoordinatesR19.upper x.toAdd)))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.diagonalElement_val (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (t : F13) (ht : t ≠ 0), (diagonalElement eQ t ht : Q) = coordinateMap eQ (SL2BruhatCoordinatesR19.diagonal t ht)))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.unipotent_injective (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13), Function.Injective (unipotent eQ)))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.diagonal_conjugates (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (t : F13) (ht : t ≠ 0) (x : F13), diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x) * (diagonalElement eQ t ht)⁻¹ = unipotent eQ (Multiplicative.ofAdd (t ^ 2 * x))))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_factorization (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ), ∃ (t : F13) (ht : t ≠ 0) (x : F13), d = diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x)))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_conjugates (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (d : borel eQ), ∃ (t : F13) (_ : t ≠ 0), ∀ x : F13, d * unipotent eQ (Multiplicative.ofAdd x) * d⁻¹ = unipotent eQ (Multiplicative.ofAdd (t ^ 2 * x))))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.square_iff_mem (← `(term|
      ∀ a : F13, (∃ t : F13, t ≠ 0 ∧ t ^ 2 = a) ↔ a ∈ squareMultipliers))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.squareMultipliers_card (← `(term|
      squareMultipliers.card = 6))
    checkType `Feit.CoverThreeG23OriginalBorelSquareActionR69.multiplier_iff (← `(term|
      ∀ {Q : Type} [Group Q] (eQ : Q ≃* PSL13) (a : F13), (∃ d : borel eQ, ∀ x : F13, d * unipotent eQ (Multiplicative.ofAdd x) * d⁻¹ = unipotent eQ (Multiplicative.ofAdd (a * x))) ↔ a ∈ squareMultipliers))

-- Independently elaborate the literal quotient, actual Borel map and six residues.
run_cmd do
  liftTermElabM do
    let checkValue (target : Name) (stx : Syntax) : Lean.Elab.Term.TermElabM Unit := do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing coordinate VALUE"
      let expected ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
          expected.hasFVar || expected.hasLooseBVars then throwError "Unclean expected coordinate"
      unless (← isDefEq value expected) do throwError "Literal coordinate VALUE differs {target}"
      let expectedType ← inferType expected
      unless (← isDefEq expectedType info.type) do throwError "Coordinate TYPE differs"
      for e in #[(← instantiateMVars expected),(← instantiateMVars expectedType)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison coordinate"
      logInfo m!"FEIT_EXACT_COORDINATE_VALUE_PASS {target}"
    checkValue `Feit.CoverThreeG23OriginalBorelSquareActionR69.quotientMap
      (← `(term| (QuotientGroup.mk' (Subgroup.center SL13) : SL13 →* PSL13)))
    checkValue `Feit.CoverThreeG23OriginalBorelSquareActionR69.borel
      (← `(term| fun {Q : Type} [Group Q] (eQ : Q ≃* PSL13) =>
        upperBorel.map (eQ.symm.toMonoidHom.comp quotientMap)))
    checkValue `Feit.CoverThreeG23OriginalBorelSquareActionR69.squareMultipliers
      (← `(term| ({1, 3, 4, 9, 10, 12} : Finset F13)))

-- Complete generic cached coordinate TYPES, with one independent rigid universe.
run_cmd do
  liftTermElabM do
    let rigidField : TSyntax `level := ⟨mkIdent `auditField⟩
    unless (← Lean.Elab.Term.getLevelNames).contains `auditField do
      throwError "Missing independent rigid universe"
    let checkCached (target : Name) (stx : Syntax) : Lean.Elab.Term.TermElabM Unit := do
      let info ← getConstInfo target
      unless info.levelParams.length == 1 do throwError "Cached field universe count differs"
      let some value := info.value? (allowOpaque := true) | throwError "Missing cached VALUE"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached provider"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean cached provider"
      let actual := info.type.instantiateLevelParams info.levelParams [.param `auditField]
      let expected ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      unless (← isDefEq actual expected) do throwError "Complete cached TYPE differs"
      for e in #[(← instantiateMVars actual),(← instantiateMVars expected)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean compared cached TYPE"
      logInfo m!"FEIT_CACHED_COMPLETE_TYPE_PASS {target}: {actual}"
      logInfo m!"FEIT_CACHED_FLAGS {target} all10False=true safe=true partial=false"
    checkCached `Feit.SL2BruhatCoordinatesR19.upper_decomposition
      (← `(term| ∀ {k : Type $rigidField} [Field k] (g : SL(2, k)) (hc : g 1 0 = 0),
        g = SL2BruhatCoordinatesR19.diagonal (g 0 0)
          (SL2BruhatCoordinatesR19.upper_left_ne_zero g hc) *
            SL2BruhatCoordinatesR19.upper (g 0 1 / g 0 0)))
    checkCached `Feit.SL2BruhatCoordinatesR19.diagonal_upper_conjugate
      (← `(term| ∀ {k : Type $rigidField} [Field k] (t : k) (ht : t ≠ 0) (x : k),
        SL2BruhatCoordinatesR19.diagonal t ht * SL2BruhatCoordinatesR19.upper x *
          (SL2BruhatCoordinatesR19.diagonal t ht)⁻¹ =
            SL2BruhatCoordinatesR19.upper (t ^ 2 * x)))

run_cmd do
  liftTermElabM do
    let cleanOpen (e : Expr) : MetaM Unit := do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasLooseBVars then
        throwError "Unclean open contract"
      let lctx ← getLCtx
      if (e.find? fun sub => match sub with
          | .fvar id => !lctx.contains id | _ => false).isSome then
        throwError "Foreign local in contract"
    let rec clauses (fuel index : Nat) (e : Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Result clause bound exceeded"
      | fuel+1 =>
        cleanOpen e
        if e.isAppOfArity ``And 2 then
          let args := e.getAppArgs
          logInfo m!"FEIT_RESULT_CLAUSE {index}: {args[0]!}"
          clauses fuel (index+1) args[1]!
        else
          unless index == 10 do throwError "Expected10 product/action clauses"
          logInfo m!"FEIT_RESULT_CLAUSE {index}: {e}"
    let rec witnesses (fuel index : Nat) (e : Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Existential bound exceeded"
      | fuel+1 =>
        cleanOpen e
        if index == 4 then clauses 12 1 e
        else
          unless e.isAppOfArity ``Exists 2 do throwError "Expected constructed product witness"
          let predicate := e.getAppArgs[1]!
          let .lam n domain body bi := predicate | throwError "Expected literal witness predicate"
          logInfo m!"FEIT_WITNESS {index} {n}: {domain}"
          withLocalDecl n bi domain fun x => witnesses fuel (index+1) (body.instantiate1 x)
    let required : Array Name := #[`N,`A,`Q,`T,`pi,`hpi,`hker,`hcardZ,`j,`hj,`C,`hcardC,`eQ]
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array Expr)
        (names contexts : Array Name) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Public telescope exceeded64 visits"
      | fuel+1 =>
        match e with
        | .forallE n domain body bi =>
          cleanOpen domain
          if #[`hBorel,`hSection,`hAction,`hComplement,`hProduct,`hConclusion].contains n then
            throwError "Unexpected outcome input"
          logInfo m!"FEIT_DOMAIN {inputs.size} {n} {repr bi}: {domain}"
          withLocalDecl n bi domain fun x =>
            visit fuel (body.instantiate1 x) (inputs.push x) (names.push n) contexts
        | .letE n domain value body nondep =>
          cleanOpen domain
          cleanOpen value
          logInfo m!"FEIT_CONTEXT {n} nondep={nondep}: {domain} := {value}"
          withLetDecl n domain value (nondep := nondep) fun x =>
            visit fuel (body.instantiate1 x) inputs names (contexts.push n)
        | .mdata _ body => visit fuel body inputs names contexts
        | _ =>
          cleanOpen e
          unless inputs.size == 17 && contexts == #[`D,`H] do
            throwError "Expected17 domains and literal D/H"
          for n in required do
            unless names.contains n do throwError "Missing original input"
          for x in inputs do
            let domain ← inferType x
            if (← isDefEq domain e) then throwError "Direct result input"
            cleanOpen (← instantiateMVars domain)
          cleanOpen (← instantiateMVars e)
          logInfo m!"FEIT_COUNTS forall={inputs.size} named={required.size} contexts={contexts.size}"
          witnesses 6 0 e
    let info ← getConstInfo `Feit.CoverThreeG23OriginalBorelSquareActionR69.original_borel_product_square_action
    visit 64 info.type #[] #[] #[]

-- Per-target positive raw VALUE edges, never imported proof unfolding.
run_cmd do
  let requirements : Array (Name × Array Name) := #[
    (`Feit.CoverThreeG23OriginalBorelSquareActionR69.original_borel_product_square_action,
      #[`Feit.CoverThreeG23OriginalBorelProductR69.original_borel_product,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.unipotent_injective,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_factorization,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.diagonal_conjugates,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.multiplier_iff,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.squareMultipliers_card]),
    (`Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_factorization,
      #[`Feit.SL2BruhatCoordinatesR19.upper_decomposition]),
    (`Feit.CoverThreeG23OriginalBorelSquareActionR69.diagonal_conjugates,
      #[`Feit.SL2BruhatCoordinatesR19.diagonal_upper_conjugate]),
    (`Feit.CoverThreeG23OriginalBorelSquareActionR69.unipotent_injective,
      #[`Matrix.SpecialLinearGroup.transvection_mem_center_iff]),
    (`Feit.CoverThreeG23OriginalBorelSquareActionR69.multiplier_iff,
      #[`Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_conjugates,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.unipotent_injective,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.square_iff_mem]),
    (`Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_conjugates,
      #[`Feit.CoverThreeG23OriginalBorelSquareActionR69.borel_factorization,
        `Feit.CoverThreeG23OriginalBorelSquareActionR69.diagonal_conjugates])]
  for (target,required) in requirements do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing raw root"
    let mut pending := [value]
    let mut visited : Std.HashSet ExprStructEq := {}
    let mut found : Array Name := #[]
    let mut count : Nat := 0
    for _ in [:65536] do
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
