import Feit.AxiomGate
import Feit.OddDOriginalRegularAdjointProjectionR67

/-! Strict own audit of literal qReg/kappa. All fourteen authored TYPE/VALUEs,
exact main and external private contracts, nonreducing input domains, direct
conclusion controls, bounded raw provider occurrences, all generated inventory
and ordinary module axioms are mandatory. No external proof is recompiled.
Provider occurrence is not a computational-relevance or exact-argument test;
complete source and actual-output review remain separate mandatory gates. -/
open Lean Meta Elab Command
open Feit.OddDOriginalRegularAdjointProjectionR67
open Feit.OddDOriginalDiagonalQuotientR57 Feit.OddDOriginalBoundaryCoordinatesR57
open Feit.OddDOriginalEquivariantSpinEmbeddingR59
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let moduleName := `Feit.OddDOriginalRegularAdjointProjectionR67
  let definitions : Array Name := #[`qReg, `Fad, `Aad, `fixedProjection, `kappa]
  for suffix in #[`qReg, `qReg_representative, `qReg_spin, `Fad, `Aad, `Fad_representative, `qReg_frobenius, `fixedProjection, `kappa, `kappa_value, `kappa_surjective, `kappa_spinIntoN, `kappa_spinEquivN, `kappa_N_square] do
    let target := moduleName ++ suffix
    let info ← getConstInfo target
    match info with
    | .defnInfo _ => unless definitions.contains suffix do throwError "Unexpected definition {target}"
    | .thmInfo _ => if definitions.contains suffix then throwError "Expected definition {target}"
    | _ => throwError "Unexpected kind {target}"
    unless info.levelParams.isEmpty do throwError "Expected concrete Type0 declaration {target}"
    let some value := info.value? (allowOpaque := true) | throwError "Missing actual VALUE {target}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Stored expression is not closed and clean {target}"
    logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_TYPE {target}: {info.type}"
    logInfo m!"FEIT_AXIOMS {target}: {← Lean.collectAxioms target}"
    withScope (fun scope => { scope with opts := scope.opts.setBool `pp.proofs true }) do
      logInfo m!"FEIT_VALUE {target}: {value}"
    liftTermElabM do
      let rec visit (fuel : Nat) (e : Expr) (count : Nat) : MetaM Unit := do
        match fuel with
        | 0 => throwError "Telescope exceeded64 {target}"
        | fuel+1 =>
          match e with
          | .forallE n t b bi =>
            if #[`hcover, `honto, `hSurjective, `hProjection, `hGeneration,
                `hactor, `hMatched, `hConclusion].contains n then
              throwError "Unexpected outcome input {n} in {target}"
            logInfo m!"FEIT_DOMAIN {target} {count} {n}: {t}"
            withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (count+1)
          | .letE .. => throwError "Unexpected outer let {target}"
          | _ => logInfo m!"FEIT_RESULT {target} domains={count}: {e}"
      visit 64 info.type 0

feit_assert_module_axioms Feit.OddDOriginalRegularAdjointProjectionR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.qReg_representative
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.qReg_spin
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.Fad_representative
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.qReg_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.kappa_value
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.kappa_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.kappa_spinIntoN
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.kappa_spinEquivN
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularAdjointProjectionR67.kappa_N_square

-- Compare the complete stored surjectivity TYPE to the same explicit original inputs.
run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.OddDOriginalRegularAdjointProjectionR67.kappa_surjective
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {H T : Type} [Group H] [CommGroup T]
        (FH : H →* H) (FZ : Subgroup.center H →* Subgroup.center H)
        (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
        (j : Subgroup.center H →* T) (FT : T →* T)
        (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
        {G : Type} [Group G]
        (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
          (MonoidHom.id ((H × T) ⧸ diagonalKernel j)))
        (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t),
        Function.Surjective (kappa FH FZ hFZ j FT hjF model))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
        expected.hasFVar || expected.hasLooseBVars then throwError "Expected contract is not clean"
    unless (← isDefEq info.type expected) do throwError "Wrong SAME-model kappa contract"
    logInfo m!"FEIT_KAPPA_EXACT_TYPE_PASS: {info.type}"

-- The cached private lemma is specialized to the SAME Type0 carriers, not guessed by suffix.
run_cmd do
  let parent := `Feit.OddDOriginalY1CaseARegularLiftR67
  let target := Lean.mkPrivateNameCore parent (parent ++ `regular_lift_of_adjoint_fixed)
  let .thmInfo info ← getConstInfo target | throwError "Expected cached regular lift theorem"
  for e in #[info.type,info.value] do
    if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
      throwError "Cached regular lift not closed and clean"
  let axioms ← Lean.collectAxioms target
  for a in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected cached lift axiom {a}"
  liftTermElabM do
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {H T G : Type} [Group H] [CommGroup T] [Group G]
        (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
        (FZ : Subgroup.center H →* Subgroup.center H)
        (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
        (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
        (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
          (MonoidHom.id ((H × T) ⧸ diagonalKernel j)))
        (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t)
        (v : H) (hv : QuotientGroup.mk' (Subgroup.center H) (FH v) =
          QuotientGroup.mk' (Subgroup.center H) v),
        ∃ (a : G) (t : T), (model a).val =
          QuotientGroup.mk' (diagonalKernel j) (v,t))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
        expected.hasFVar || expected.hasLooseBVars then throwError "Expected private contract not clean"
    let specialized := info.type.instantiateLevelParams info.levelParams
      (List.replicate info.levelParams.length Level.zero)
    unless (← isDefEq specialized expected) do throwError "Cached lift TYPE differs at Type0"
    logInfo m!"FEIT_CACHED_LIFT_TYPE_PASS {target}: {info.type}"
  logInfo m!"FEIT_CACHED_LIFT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={info.value.hasSorry} valueSynthetic={info.value.hasSyntheticSorry} valueMVar={info.value.hasMVar} valueFVar={info.value.hasFVar} valueLoose={info.value.hasLooseBVars}"
  logInfo m!"FEIT_CACHED_LIFT_AXIOMS {target}: {axioms}"
  withScope (fun scope => { scope with opts := scope.opts.setBool `pp.proofs true }) do
    logInfo m!"FEIT_CACHED_LIFT_VALUE {target}: {info.value}"

-- Each positive provider search retains65536 pops; no unfolding or completeness claim.
run_cmd do
  let moduleName := `Feit.OddDOriginalRegularAdjointProjectionR67
  let parent := `Feit.OddDOriginalY1CaseARegularLiftR67
  let cached := Lean.mkPrivateNameCore parent (parent ++ `regular_lift_of_adjoint_fixed)
  for (suffix, providers) in #[
      (`qReg, #[`QuotientGroup.map, `MonoidHom.fst]),
      (`Fad, #[`QuotientGroup.map]),
      (`kappa, #[moduleName ++ `fixedProjection]),
      (`kappa_surjective, #[cached]),
      (`kappa_spinIntoN, #[`Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_model]),
      (`kappa_spinEquivN, #[moduleName ++ `kappa_spinIntoN])] do
    let target := moduleName ++ suffix
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing provider consumer"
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
        count := count + 1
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
      unless seen.contains p do throwError "Required raw VALUE provider not observed within65536: {p} in {target}"
      logInfo m!"FEIT_PROVIDER {target}: {p} nodes={count} pending={pending.length} positiveOnly=true"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRegularAdjointProjectionR67
  let some moduleIndex := environment.getModuleIdx? moduleName | throwError "Missing owned module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
  let mut count : Nat := 0
  for target in moduleData.constNames do
    let info ← getConstInfo target
    if info.type.hasSorry || info.type.hasSyntheticSorry || info.type.hasMVar ||
        info.type.hasFVar || info.type.hasLooseBVars then throwError "Bad inventory TYPE {target}"
    if let some value := info.value? (allowOpaque := true) then
      if value.hasSorry || value.hasSyntheticSorry || value.hasMVar ||
          value.hasFVar || value.hasLooseBVars then throwError "Bad inventory VALUE {target}"
    else
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Missing ordinary inventory VALUE {target}"
    let kind := match info with
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {target} kind={kind}"
    count := count+1
  logInfo m!"FEIT_INVENTORY_TOTAL {count}"
