import Feit.AxiomGate
import Feit.CoverThreeG23OriginalBorelProductR69

/-! Exact actual-map audit of the new original Borel product construction.
Expected propositions are independently elaborated text, never extracted from
the stored proof. Raw provider occurrences are positive evidence only.
-/
open Lean Meta Elab Command
open Feit
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelProductR69
    | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module inventory"
  let helpers := data.constNames.filter (fun n => privateToUserName? n ==
    some `Feit.CoverThreeG23OriginalBorelProductR69.section_of_double_cover)
  unless helpers.size == 1 do throwError "Expected unique original section helper"
  for target in #[`Feit.CoverThreeG23OriginalBorelProductR69.original_borel_product, helpers[0]!] do
    let info ← getConstInfo target
    unless (match info with | .thmInfo _ => true | _ => false) do
      throwError "Selected declaration is not an ordinary theorem"
    if info.isUnsafe || info.isPartial || !info.levelParams.isEmpty then
      throwError "Unexpected safety or universe parameters"
    let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean selected stored expression"
    logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_TYPE {target}: {info.type}"
    logInfo m!"FEIT_AXIOMS {target}: {← Lean.collectAxioms target}"
    withScope (fun scope => {scope with opts := scope.opts.setBool `pp.proofs true}) do
      logInfo m!"FEIT_VALUE {target}: {value}"

feit_assert_module_axioms Feit.CoverThreeG23OriginalBorelProductR69

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.CoverThreeG23OriginalBorelProductR69.original_borel_product
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {N A Q T : Type} [Group N] [Group A] [Group Q] [Group T]
        (pi : N →* A) (hpi : Function.Surjective pi)
        (hker : pi.ker = Subgroup.center N)
        (hcardZ : Nat.card (Subgroup.center N) = 3)
        (j : Q →* A) (hj : Function.Injective j)
        (C : UniversalPerfectCentralCover T Q)
        (hcardC : Nat.card C.projection.ker = 2) (D : Subgroup Q),
        let H := (D.map j).comap pi
        ∃ (s : Q →* N) (hZ : Subgroup.center N ≤ H)
          (hD : ∀ b : D, s (b : Q) ∈ H) (e : H ≃* Subgroup.center N × D),
          (∀ u, pi (s u) = j u) ∧ Function.Injective s ∧
          (∀ z : Subgroup.center N, e ⟨z, hZ z.property⟩ = (z, 1)) ∧
          (∀ b : D, e ⟨s (b : Q), hD b⟩ = (1, b)) ∧
          (∀ (z : Subgroup.center N) (b : D),
            (e.symm (z, b) : N) = (z : N) * s (b : Q)))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
        expected.hasFVar || expected.hasLooseBVars then throwError "Unclean public expected TYPE"
    unless (← isDefEq info.type expected) do throwError "Literal actual-map product contract differs"
    let expectedSort ← inferType expected
    unless (← isDefEq expectedSort (mkSort .zero)) do throwError "Expected contract is not Prop"
    for e in #[(← instantiateMVars expected), (← instantiateMVars info.type),
        (← instantiateMVars expectedSort)] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean post-comparison public contract"
    logInfo m!"FEIT_EXACT_PUBLIC_TYPE_PASS {info.name}"

run_cmd do
  liftTermElabM do
    let env ← getEnv
    let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelProductR69
      | throwError "Missing module"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data"
    let helpers := data.constNames.filter (fun n => privateToUserName? n ==
      some `Feit.CoverThreeG23OriginalBorelProductR69.section_of_double_cover)
    unless helpers.size == 1 do throwError "Missing unique section helper"
    let info ← getConstInfo helpers[0]!
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {N A Q T : Type} [Group N] [Group A] [Group Q] [Group T]
        (pi : N →* A) (hpi : Function.Surjective pi)
        (hker : pi.ker = Subgroup.center N)
        (hcardZ : Nat.card (Subgroup.center N) = 3)
        (j : Q →* A) (hj : Function.Injective j)
        (C : UniversalPerfectCentralCover T Q)
        (hcardC : Nat.card C.projection.ker = 2),
        ∃ s : Q →* N, (∀ q, pi (s q) = j q) ∧ Function.Injective s)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
        expected.hasFVar || expected.hasLooseBVars then throwError "Unclean helper expected TYPE"
    unless (← isDefEq info.type expected) do throwError "Section helper contract differs"
    for e in #[(← instantiateMVars expected), (← instantiateMVars info.type)] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean post-comparison helper contract"
    logInfo m!"FEIT_EXACT_HELPER_TYPE_PASS {info.name}"

run_cmd do
  liftTermElabM do
    let required : Array Name := #[`N, `A, `Q, `T, `pi, `hpi, `hker, `hcardZ,
      `j, `hj, `C, `hcardC, `D]
    let cleanOpen (label : String) (e : Expr) : MetaM Unit := do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasLooseBVars then
        throwError "Unclean open expression: {label}"
      let lctx ← getLCtx
      if (e.find? fun sub => match sub with
          | .fvar id => !lctx.contains id | _ => false).isSome then
        throwError "Foreign local variable: {label}"
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array Expr)
        (names contexts : Array Name) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Product audit telescope exceeded64 visits"
      | fuel+1 =>
        match e with
        | .forallE n domain body bi =>
          cleanOpen "input" domain
          if #[`s, `e, `hSection, `hComplement, `hProduct, `hBorel, `hConclusion].contains n then
            throwError "Unexpected construction outcome input {n}"
          logInfo m!"FEIT_DOMAIN index={inputs.size} name={n} binderInfo={repr bi}: {domain}"
          withLocalDecl n bi domain fun x =>
            visit fuel (body.instantiate1 x) (inputs.push x) (names.push n) contexts
        | .letE n domain value body nondep =>
          cleanOpen "context TYPE" domain
          cleanOpen "context VALUE" value
          logInfo m!"FEIT_CONTEXT {n} nondep={nondep}: {domain} := {value}"
          withLetDecl n domain value (nondep := nondep) fun x =>
            visit fuel (body.instantiate1 x) inputs names (contexts.push n)
        | .mdata _ body => visit fuel body inputs names contexts
        | _ =>
          cleanOpen "result" e
          unless e.isAppOfArity ``Exists 2 do throwError "Expected constructed section existential"
          unless inputs.size == 17 && contexts == #[`H] do
            throwError "Expected17 input slots and literal H context"
          for n in required do
            unless names.contains n do throwError "Missing actual original input {n}"
          for x in inputs do
            let domain ← inferType x
            if (← isDefEq domain e) then throwError "Direct result input"
            cleanOpen "post-comparison input" (← instantiateMVars domain)
          cleanOpen "post-comparison result" (← instantiateMVars e)
          logInfo m!"FEIT_COUNTS forall={inputs.size} named={required.size} contexts={contexts.size}"
          logInfo m!"FEIT_RESULT {e}"
    let info ← getConstInfo `Feit.CoverThreeG23OriginalBorelProductR69.original_borel_product
    visit 64 info.type #[] #[] #[]

-- Positive raw evidence only, including the actual universal structure field.
-- No imported VALUE is unfolded, and all pops including repeats are charged.
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelProductR69
    | throwError "Missing module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data"
  let helpers := data.constNames.filter (fun n => privateToUserName? n ==
    some `Feit.CoverThreeG23OriginalBorelProductR69.section_of_double_cover)
  unless helpers.size == 1 do throwError "Missing unique helper"
  let publicInfo ← getConstInfo `Feit.CoverThreeG23OriginalBorelProductR69.original_borel_product
  let helperInfo ← getConstInfo helpers[0]!
  let some publicValue := publicInfo.value? (allowOpaque := true) | throwError "Missing public VALUE"
  let some helperValue := helperInfo.value? (allowOpaque := true) | throwError "Missing helper VALUE"
  let mut pending := [publicValue,helperValue]
  let mut visited : Std.HashSet ExprStructEq := {}
  let mut count : Nat := 0
  let mut helperSeen := false
  let mut universalSeen := false
  let mut powerSeen := false
  let mut descentSeen := false
  for _ in [:65536] do
    if helperSeen && universalSeen && powerSeen && descentSeen then break
    match pending with
    | [] => break
    | e :: rest =>
      pending := rest
      count := count+1
      let key : ExprStructEq := ⟨e⟩
      if visited.contains key then continue
      visited := visited.insert key
      if e.isConstOf helpers[0]! then helperSeen := true
      if e.isConstOf ``UniversalPerfectCentralCover.universal then universalSeen := true
      if e.isConstOf ``pow_card_eq_one' then powerSeen := true
      if e.isConstOf ``MonoidHom.liftOfSurjective ||
          e.isConstOf ``MonoidHom.liftOfRightInverse then descentSeen := true
      match e with
      | .proj structName fieldIndex body =>
        if structName == ``UniversalPerfectCentralCover && fieldIndex == 4 then
          universalSeen := true
        pending := body :: pending
      | .app f a => pending := f :: a :: pending
      | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
      | .letE _ t v b _ => pending := v :: b :: t :: pending
      | .mdata _ body => pending := body :: pending
      | _ => pure ()
  unless helperSeen && universalSeen && powerSeen && descentSeen do
    throwError "Missing positive original construction provider within65536 pops"
  logInfo m!"FEIT_PROVIDER_PASS helper={helperSeen} universalField={universalSeen} powerCard={powerSeen} descent={descentSeen} rawPops={count} pending={pending.length} positiveOnly=true"

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23OriginalBorelProductR69
    | throwError "Missing module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data"
  let mut count : Nat := 0
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial owned declaration"
    let some value := info.value? (allowOpaque := true) | throwError "Missing owned stored VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean owned declaration {target}"
    logInfo m!"FEIT_INVENTORY {target} typeAndValueClean=true"
    count := count+1
  logInfo m!"FEIT_INVENTORY_COUNT {count}"
