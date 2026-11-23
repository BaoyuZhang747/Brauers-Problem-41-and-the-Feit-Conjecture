import Feit.AxiomGate
import Feit.EvenSymplecticSelectedQuotientR68

/-! Focused strict audit, not a new mathematics premise. Exact stored contracts,
closed TYPE/VALUE flags, positive actual VALUE provider occurrences, all owned
inventory and standard axioms are mandatory. Provider occurrence is not an
argument-identity or computational-relevance test; independent source and actual
output review are still required. Printing fails closed if selected expressions
contain the standard omission glyph or exceed the bounded output allowance. -/
open Lean Meta Elab Command
open Feit CyclicAutomorphismAmbient
open Feit.EvenSymplecticSelectedQuotientR68
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.proofs true
set_option pp.deepTerms true

run_cmd do
  liftTermElabM do
    let expectedLiteral ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] (psi : MulAut S) (L : Subgroup S),
        let B := CyclicLiftQuotientR14.carrier psi L 1
        let M := (normal psi).subgroupOf B
        let b := CyclicLiftQuotientR14.generator psi L 1
        Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
          orderOf (QuotientGroup.mk' M b) = orderOf psi)) none
    let expectedSelected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] [Finite S] (phi : MulAut S) (chi : Irr S)
        (L : Subgroup S),
        let psi := phi ^ (orderOf phi /
          Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
        let B := CyclicLiftQuotientR14.carrier psi L 1
        let M := (normal psi).subgroupOf B
        let b := CyclicLiftQuotientR14.generator psi L 1
        Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
          orderOf (QuotientGroup.mk' M b) =
            Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0, expectedDomains, expectedLets) in #[
        (`Feit.EvenSymplecticSelectedQuotientR68.literal_quotient_data,
          expectedLiteral, 4, 3),
        (`Feit.EvenSymplecticSelectedQuotientR68.selected_quotient_data,
          expectedSelected, 6, 4)] do
      let .thmInfo info ← getConstInfo target | throwError "Expected theorem {target}"
      unless info.levelParams.isEmpty do throwError "Unexpected universe parameters {target}"
      let expected ← instantiateMVars expected0
      for e in #[expected, info.type, info.value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean or open exact contract/value {target}"
      unless (← isDefEq info.type expected) do
        throwError "Wrong literal MC/selected-character quotient contract {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={info.value.hasSorry} valueSynthetic={info.value.hasSyntheticSorry} valueMVar={info.value.hasMVar} valueFVar={info.value.hasFVar} valueLoose={info.value.hasLooseBVars}"
      for (label, e) in #[("TYPE", info.type), ("VALUE", info.value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.contains '⋯' then throwError "Selected {label} printer omission {target}"
        if rendered.length > 100000 then throwError "Selected {label} exceeds100000 characters {target}"
        logInfo m!"FEIT_{label} {target}: {rendered}"
      let rec visit (fuel : Nat) (e : Expr) (domains lets : Nat) : MetaM Unit := do
        match fuel with
        | 0 => throwError "Telescope exceeds16 {target}"
        | fuel+1 =>
          match e with
          | .forallE n t b bi =>
            unless lets == 0 do throwError "Unexpected forall after lets {target}"
            logInfo m!"FEIT_DOMAIN {target} {domains} {n}: {t}"
            withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (domains+1) lets
          | .letE n t v b _ =>
            logInfo m!"FEIT_LET {target} {lets} {n}: {t} := {v}"
            withLetDecl n t v fun x => visit fuel (b.instantiate1 x) domains (lets+1)
          | _ =>
            unless domains == expectedDomains && lets == expectedLets do
              throwError "Wrong exact domain/let count {target}: {domains}/{lets}"
            logInfo m!"FEIT_RESULT {target} domains={domains} lets={lets}: {e}"
      visit 16 info.type 0 0

feit_assert_module_axioms Feit.EvenSymplecticSelectedQuotientR68
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticSelectedQuotientR68.literal_quotient_data
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticSelectedQuotientR68.selected_quotient_data

-- Inspect the exact cached providers without recompiling or expanding their proofs.
run_cmd do
  for target in #[
      `Feit.CoprimeMultiplicitySourceGeometryR2.quotientEquiv,
      `Feit.CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk,
      `Feit.CyclicLiftQuotientR14.ambient_cover,
      `Feit.CyclicLiftGeometryR14.lift_quotient,
      `Feit.CyclicAutomorphismAmbient.generator_spans,
      `Feit.CyclicAutomorphismAmbient.generator_order,
      `Feit.CyclicCharacterStabilizerR12.selected_data] do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing cached VALUE {target}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean cached provider {target}"
    let axioms ← Lean.collectAxioms target
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected cached axiom {a}"
    logInfo m!"FEIT_CACHED_TYPE {target}: {info.type}"
    logInfo m!"FEIT_CACHED_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_CACHED_AXIOMS {target}: {axioms}"

-- Positive occurrence checks only, bounded65536 raw pops per selected proof.
run_cmd do
  for (target, providers) in #[
      (`Feit.EvenSymplecticSelectedQuotientR68.literal_quotient_data, #[
        `Feit.CoprimeMultiplicitySourceGeometryR2.quotientEquiv,
        `Feit.CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk,
        `Feit.CyclicLiftQuotientR14.ambient_cover,
        `Feit.CyclicLiftGeometryR14.lift_quotient,
        `Feit.CyclicAutomorphismAmbient.generator_spans,
        `Feit.CyclicAutomorphismAmbient.generator_order]),
      (`Feit.EvenSymplecticSelectedQuotientR68.selected_quotient_data, #[
        `Feit.EvenSymplecticSelectedQuotientR68.literal_quotient_data,
        `Feit.CyclicCharacterStabilizerR12.selected_data])] do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing selected provider VALUE"
    let mut pending := [value]
    let mut seen : Array Name := #[]
    let mut visited : Std.HashSet ExprStructEq := {}
    let mut count : Nat := 0
    for _ in [:65536] do
      if providers.all (fun p => seen.contains p) then break
      match pending with
      | [] => break
      | e :: rest =>
        pending := rest
        count := count+1
        let key : ExprStructEq := ⟨e⟩
        if visited.contains key then continue
        visited := visited.insert key
        match e with
        | .const n _ => if !seen.contains n then seen := seen.push n
        | .app f a => pending := f :: a :: pending
        | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
        | .letE _ t v b _ => pending := v :: b :: t :: pending
        | .mdata _ b | .proj _ _ b => pending := b :: pending
        | _ => pure ()
    for p in providers do
      unless seen.contains p do throwError "Required raw VALUE edge not observed within65536: {p} in {target}"
      logInfo m!"FEIT_PROVIDER {target}: {p} nodes={count} pending={pending.length} positiveOnly=true"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenSymplecticSelectedQuotientR68
  let some moduleIndex := environment.getModuleIdx? moduleName | throwError "Missing owned module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
  let mut count : Nat := 0
  for target in moduleData.constNames do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE {target}"
    match info with
    | .thmInfo _ | .defnInfo _ => pure ()
    | _ => throwError "Unexpected declaration kind {target}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean owned inventory expression {target}"
    logInfo m!"FEIT_INVENTORY {target}: {info.type}"
    logInfo m!"FEIT_INVENTORY_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    count := count+1
  unless count >= 2 do throwError "Missing authored declarations in owned inventory"
  logInfo m!"FEIT_INVENTORY_TOTAL {count}"
