import Feit.AxiomGate
import Feit.EvenSymplecticSelectedReturnR69

/-! Focused exact audit of the chosen actual stabilizer period and SAME-Phi
return. Both stored TYPEs are reconstructed independently, including the literal
MC quotient, actual character and all eight return clauses. Closed flags,
standard axioms, positive actual VALUE provider occurrences and full unfiltered
owned inventory are mandatory. Provider occurrences do not check argument
identity or computational relevance; source and actual-output review remain.
The selected TYPEs and VALUEs must print without omission within100000chars. -/
open Lean Meta Elab Command
open Feit CyclicAutomorphismAmbient
open Feit.EvenSymplecticSelectedReturnR69
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.proofs true
set_option pp.deepTerms true

universe uReturn
-- Local quotation hygiene follows the previously accepted explicit-level audit pattern.
set_option hygiene false in
run_cmd do
  liftTermElabM do
    let expectedPeriod ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] [Finite S] (phi : MulAut S) (chi : Irr S)
        (f : ℕ) (hFieldOrder : orderOf phi = f),
        let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
        let d := orderOf phi / c
        let rGeom := c - 1
        0 < c ∧ rGeom + 1 = c ∧ 0 < d ∧ d * (rGeom + 1) = f)) none
    let expectedSelected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] [Finite S] {E : Type uReturn} [Monoid E]
        (phi : MulAut S) (chi : Irr S) (L : Subgroup S)
        (f : ℕ) (hFieldOrder : orderOf phi = f) (Phi : E),
        let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
        let d := orderOf phi / c
        let rGeom := c - 1
        let psi := phi ^ d
        let B := CyclicLiftQuotientR14.carrier psi L 1
        let M := (normal psi).subgroupOf B
        let b := CyclicLiftQuotientR14.generator psi L 1
        rGeom + 1 = c ∧
          0 < d ∧
          d * (rGeom + 1) = f ∧
          Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
          orderOf (QuotientGroup.mk' M b) = rGeom + 1 ∧
          (Phi ^ d) ^ (rGeom + 1) = Phi ^ f ∧
          b ^ (rGeom + 1) = 1 ∧
          CyclicQuotientActionExtension.powerElement M b = 1)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0, expectedDomains, expectedLets, expectedClauses, expectedUniverses) in #[
        (`Feit.EvenSymplecticSelectedReturnR69.canonical_period_data,
          expectedPeriod, 7, 3, 4, 0),
        (`Feit.EvenSymplecticSelectedReturnR69.selected_return_data,
          expectedSelected, 11, 7, 8, 1)] do
      let .thmInfo info ← getConstInfo target | throwError "Expected theorem {target}"
      unless info.levelParams.length == expectedUniverses do
        throwError "Wrong universe arity {target}"
      let actualType := if expectedUniverses == 0 then info.type else
        info.type.instantiateLevelParams info.levelParams [Level.param `uReturn]
      let expected ← instantiateMVars expected0
      for e in #[expected, actualType, info.type, info.value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean/open exact contract/value {target}"
      unless (← isDefEq actualType expected) do
        throwError "Wrong exact SAME-chi/MC/period/Phi contract {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target} universes={expectedUniverses}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={info.value.hasSorry} valueSynthetic={info.value.hasSyntheticSorry} valueMVar={info.value.hasMVar} valueFVar={info.value.hasFVar} valueLoose={info.value.hasLooseBVars}"
      for (label, e) in #[("TYPE", info.type), ("VALUE", info.value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.contains '⋯' then throwError "Selected {label} printer omission {target}"
        if rendered.length > 100000 then throwError "Selected {label} exceeds100000 characters {target}"
        logInfo m!"FEIT_{label} {target}: {rendered}"
      let rec leaves (fuel : Nat) (e : Expr) : MetaM Nat := do
        match fuel with
        | 0 => throwError "Result conjunction exceeds16 {target}"
        | fuel+1 =>
          if e.isAppOfArity ``And 2 then
            let args := e.getAppArgs
            return (← leaves fuel args[0]!) + (← leaves fuel args[1]!)
          else return 1
      let rec visit (fuel : Nat) (e : Expr) (domains lets : Nat) : MetaM Unit := do
        match fuel with
        | 0 => throwError "Telescope exceeds24 {target}"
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
            unless (← leaves 16 e) == expectedClauses do
              throwError "Wrong exact result clause count {target}"
            logInfo m!"FEIT_RESULT {target} domains={domains} lets={lets} clauses={expectedClauses}: {e}"
      visit 24 info.type 0 0

feit_assert_module_axioms Feit.EvenSymplecticSelectedReturnR69
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticSelectedReturnR69.canonical_period_data
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticSelectedReturnR69.selected_return_data

-- Inspect the exact cached providers without recompiling or expanding their proofs.
run_cmd do
  for target in #[
      `Feit.CyclicCharacterStabilizerR12.selected_data,
      `Feit.EvenSymplecticSelectedQuotientR68.selected_quotient_data,
      `Feit.CyclicLeviPrescribedRepresentationR29.generator_period,
      `Feit.CyclicQuotientActionExtension.powerElement] do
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
      (`Feit.EvenSymplecticSelectedReturnR69.canonical_period_data, #[
        `Feit.CyclicCharacterStabilizerR12.selected_data]),
      (`Feit.EvenSymplecticSelectedReturnR69.selected_return_data, #[
        `Feit.EvenSymplecticSelectedReturnR69.canonical_period_data,
        `Feit.EvenSymplecticSelectedQuotientR68.selected_quotient_data,
        `Feit.CyclicCharacterStabilizerR12.selected_data,
        `Feit.CyclicLeviPrescribedRepresentationR29.generator_period])] do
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
  let moduleName := `Feit.EvenSymplecticSelectedReturnR69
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
