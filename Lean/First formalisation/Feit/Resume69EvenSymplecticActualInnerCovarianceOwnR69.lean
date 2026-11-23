import Feit.AxiomGate
import Feit.EvenSymplecticActualInnerCovarianceR69

/-! Focused audit of the SAME original point model and its constructed inner
action. The public contract and three literal definition types are reconstructed;
the action VALUE is compared to the explicit composed innerHom. All eleven
authored TYPEs and VALUEs must print without omissions. Positive raw VALUE edges
do not certify application argument identity or computational relevance; the
independent source and actual-output reviews remain mandatory. -/
open Lean Meta Elab Command CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Feit CyclicAutomorphismAmbient AlgebraicSchemeActionR8
open Feit.GroupSchemeFixedPointActionR8 Feit.GroupSchemePointEndPowerR11
open Feit.GroupSchemeImageNormalizerR8 Feit.EvenSymplecticActualInnerCovarianceR69
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.proofs true
set_option pp.deepTerms true

set_option hygiene false in
run_cmd do
  liftTermElabM do
    let expectedInclusion ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] (phi : MulAut S) (L : Subgroup S),
        (normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1) →* normal phi)) none
    let expectedPoints ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] (k : Type) [Field k]
        (GA : Grp (Over (Spec (CommRingCat.of k))))
        (phi : MulAut S) (eta : S →* (base k ⟶ GA.X)),
        normal phi →* (base k ⟶ GA.X))) none
    let expectedAction ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] (k : Type) [Field k]
        (GA : Grp (Over (Spec (CommRingCat.of k))))
        (phi : MulAut S) (L : Subgroup S) (eta : S →* (base k ⟶ GA.X)),
        (normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1) →* Aut GA)) none
    let expectedActionValue ← Lean.Elab.Term.elabTerm (← `(term|
      fun {S : Type} [Group S] (k : Type) [Field k]
        (GA : Grp (Over (Spec (CommRingCat.of k))))
        (phi : MulAut S) (L : Subgroup S) (eta : S →* (base k ⟶ GA.X)) =>
        (innerHom k GA).comp
          ((normalPoints k GA phi eta).comp (normalInclusion phi L)))) none
    let expectedOriginal ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {S : Type} [Group S] (k : Type) [Field k]
        (GA : Grp (Over (Spec (CommRingCat.of k)))) [Finite S]
        {G : Type} [Group G] (phi : MulAut S) (chi : Irr S) (L : Subgroup S)
        (f : ℕ) (hFieldOrder : orderOf phi = f)
        (e : S →* G) (frob : MulAut G) (Phi : End GA)
        (pointEquiv : G ≃* (base k ⟶ GA.X))
        (hphi : ∀ s, e (phi s) = frob (e s))
        (hPointFrob : ∀ g, pointEquiv (frob g) = pointEnd k Phi (pointEquiv g)),
        let eta := pointEquiv.toMonoidHom.comp e
        let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
        let d := orderOf phi / c
        let rGeom := c - 1
        let psi := phi ^ d
        let B := CyclicLiftQuotientR14.carrier psi L 1
        let M := (normal psi).subgroupOf B
        let b := CyclicLiftQuotientR14.generator psi L 1
        let etaN := normalPoints k GA psi eta
        let Kactual := actualInnerAction k GA psi L eta
        orderOf (QuotientGroup.mk' M b) = rGeom + 1 ∧
          Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
          (∀ m, (Kactual m).hom ≫ (Phi ^ d) =
            (Phi ^ d) ≫ (Kactual (conjugationAction M b m)).hom) ∧
          (∀ (m : M) (n : normal psi), etaN n ≫ (Kactual m).hom.hom.hom =
            etaN (SkewLeviFiberProduct.action (normal psi) B m.val n)) ∧
          (∀ n : normal psi, etaN n ≫ (Phi ^ d).hom.hom =
            etaN (SkewLeviFiberProduct.action (normal psi) B b n)) ∧
          (Phi ^ d) ^ (rGeom + 1) = (Phi ^ f) ≫
            (Kactual (CyclicQuotientActionExtension.powerElement M b)).hom)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0) in #[
        (`Feit.EvenSymplecticActualInnerCovarianceR69.normalInclusion, expectedInclusion),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.normalPoints, expectedPoints),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.actualInnerAction, expectedAction),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.selected_original_covariance, expectedOriginal)] do
      let info ← getConstInfo target
      unless info.levelParams.isEmpty do throwError "Unexpected universes {target}"
      let expected ← instantiateMVars expected0
      for e in #[expected, info.type] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean exact contract {target}"
      unless (← isDefEq info.type expected) do
        throwError "Wrong exact original-model/literal-action TYPE {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target} universes=0"
    let actionInfo ← getConstInfo `Feit.EvenSymplecticActualInnerCovarianceR69.actualInnerAction
    let some actionValue := actionInfo.value? (allowOpaque := true) |
      throwError "Missing actual inner action VALUE"
    let expectedValue ← instantiateMVars expectedActionValue
    for e in #[expectedValue, actionValue] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean constructed-action VALUE"
    unless (← isDefEq actionValue expectedValue) do
      throwError "Actual action is not the literal innerHom composition"
    logInfo "FEIT_EXACT_ACTION_VALUE_PASS"

run_cmd do
  liftTermElabM do
    for (target, isTheorem) in #[
        (`Feit.EvenSymplecticActualInnerCovarianceR69.normalInclusion, false),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.normalInclusion_conjugation, true),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.normal_inner_conjugation, true),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.generator_action, true),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.normalPoints, false),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.actualInnerAction, false),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.point_power_square, true),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.generator_covariance, true),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.normal_covariance, true),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.inner_covariance, true),
        (`Feit.EvenSymplecticActualInnerCovarianceR69.selected_original_covariance, true)] do
      let info ← getConstInfo target
      match info with
      | .thmInfo _ => unless isTheorem do throwError "Expected definition {target}"
      | .defnInfo _ => if isTheorem then throwError "Expected theorem {target}"
      | _ => throwError "Unexpected selected declaration kind {target}"
      let some value := info.value? (allowOpaque := true) | throwError "Missing authored VALUE {target}"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean authored expression {target}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      for (label, e) in #[("TYPE", info.type), ("VALUE", value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.contains '⋯' then throwError "Authored {label} omission {target}"
        if rendered.length > 100000 then throwError "Authored {label} exceeds100000 characters {target}"
        logInfo m!"FEIT_{label} {target}: {rendered}"
    let info ← getConstInfo `Feit.EvenSymplecticActualInnerCovarianceR69.selected_original_covariance
    let rec leaves (fuel : Nat) (e : Expr) : MetaM Nat := do
      match fuel with
      | 0 => throwError "Result conjunction exceeds16"
      | fuel+1 =>
        if e.isAppOfArity ``And 2 then
          let args := e.getAppArgs
          return (← leaves fuel args[0]!) + (← leaves fuel args[1]!)
        else return 1
    let rec visit (fuel : Nat) (e : Expr) (domains lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Original telescope exceeds40"
      | fuel+1 =>
        match e with
        | .forallE n t b bi =>
          unless lets == 0 do throwError "Unexpected forall after result lets"
          logInfo m!"FEIT_DOMAIN {domains} {n}: {t}"
          withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (domains+1) lets
        | .letE n t v b _ =>
          logInfo m!"FEIT_LET {lets} {n}: {t} := {v}"
          withLetDecl n t v fun x => visit fuel (b.instantiate1 x) domains (lets+1)
        | _ =>
          unless domains == 19 && lets == 10 do
            throwError "Wrong exact original domain/let count {domains}/{lets}"
          unless (← leaves 16 e) == 6 do throwError "Wrong six original result clauses"
          logInfo m!"FEIT_RESULT domains={domains} lets={lets} clauses=6: {e}"
    visit 40 info.type 0 0

feit_assert_module_axioms Feit.EvenSymplecticActualInnerCovarianceR69
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticActualInnerCovarianceR69.selected_original_covariance

run_cmd do
  for target in #[
      `Feit.EvenSymplecticSelectedReturnR69.selected_return_data,
      `Feit.CyclicAutomorphismAmbient.conjugation_generator,
      `Feit.GroupSchemeImageNormalizerR8.inner_point,
      `Feit.GroupSchemeImageNormalizerR8.inner_natural,
      `Feit.GroupSchemeImageNormalizerR8.innerHom,
      `Feit.GroupSchemePointEndPowerR11.iterate_apply,
      `Function.Semiconj.iterate_right] do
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

-- Seven positive scans, each at most65536 charged raw pops; no helper expansion.
run_cmd do
  for (target, providers) in #[
      (`Feit.EvenSymplecticActualInnerCovarianceR69.actualInnerAction, #[
        `Feit.GroupSchemeImageNormalizerR8.innerHom,
        `Feit.EvenSymplecticActualInnerCovarianceR69.normalPoints,
        `Feit.EvenSymplecticActualInnerCovarianceR69.normalInclusion]),
      (`Feit.EvenSymplecticActualInnerCovarianceR69.generator_action, #[
        `Feit.CyclicAutomorphismAmbient.conjugation_generator]),
      (`Feit.EvenSymplecticActualInnerCovarianceR69.point_power_square, #[
        `Function.Semiconj.iterate_right,
        `Feit.GroupSchemePointEndPowerR11.iterate_apply]),
      (`Feit.EvenSymplecticActualInnerCovarianceR69.generator_covariance, #[
        `Feit.EvenSymplecticActualInnerCovarianceR69.generator_action,
        `Feit.EvenSymplecticActualInnerCovarianceR69.point_power_square]),
      (`Feit.EvenSymplecticActualInnerCovarianceR69.normal_covariance, #[
        `Feit.GroupSchemeImageNormalizerR8.inner_point,
        `Feit.EvenSymplecticActualInnerCovarianceR69.normal_inner_conjugation]),
      (`Feit.EvenSymplecticActualInnerCovarianceR69.inner_covariance, #[
        `Feit.GroupSchemeImageNormalizerR8.inner_natural,
        `Feit.EvenSymplecticActualInnerCovarianceR69.generator_covariance,
        `Feit.EvenSymplecticActualInnerCovarianceR69.normalInclusion_conjugation]),
      (`Feit.EvenSymplecticActualInnerCovarianceR69.selected_original_covariance, #[
        `Feit.EvenSymplecticSelectedReturnR69.selected_return_data,
        `Feit.EvenSymplecticActualInnerCovarianceR69.inner_covariance,
        `Feit.EvenSymplecticActualInnerCovarianceR69.normal_covariance,
        `Feit.EvenSymplecticActualInnerCovarianceR69.generator_covariance])] do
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
  let moduleName := `Feit.EvenSymplecticActualInnerCovarianceR69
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
  unless count >= 11 do throwError "Missing authored declarations in owned inventory"
  logInfo m!"FEIT_INVENTORY_TOTAL {count}"
