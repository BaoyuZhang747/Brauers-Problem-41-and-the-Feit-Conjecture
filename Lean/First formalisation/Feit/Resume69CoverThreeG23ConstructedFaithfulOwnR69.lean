import Feit.AxiomGate
import Feit.CoverThreeG23ConstructedFaithfulR69

/-! Focused full-contract and SAME-object audit of the constructed faithful
caller. The exact reference/model domains and result are reconstructed below.
All actual owned stored declarations are printed and checked. One shared
32768-pop positive scan covers the owned VALUES; the same-object application
checks inspect only the public proof, without unfolding imported proofs.
Positive occurrence is not a necessity or exhaustive-traversal certificate. -/

open Lean Meta Elab Command
open Feit Feit.CoverThreeG23OriginalBorelSquareActionR69
open Feit.CoverThreeG23OriginalBorelInducedR69
open Feit.CoverThreeG23OriginalBorelPeriodR69
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
attribute [local instance] Feit.CoverThreeG23OriginalBorelSquareActionR69.prime13

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23ConstructedFaithfulR69
    | throwError "Missing constructed faithful module"
  let some data := env.header.moduleData[idx.toNat]?
    | throwError "Missing complete module inventory"
  let mut count : Nat := 0
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial declaration"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing owned stored VALUE {target}"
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

feit_assert_module_axioms Feit.CoverThreeG23ConstructedFaithfulR69
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23ConstructedFaithfulR69.original_faithful

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.CoverThreeG23ConstructedFaithfulR69.original_faithful
    unless (match info with | .thmInfo _ => true | _ => false) do
      throwError "Expected ordinary theorem"
    unless info.levelParams.isEmpty do throwError "Expected actual Type0 carriers"
    let expected ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {N A Q : Type} [Group N] [Finite N]
        [IsCyclic (Subgroup.center N)] [Group A] [Group Q]
        (C_N : UniversalPerfectCentralCover N A)
        (hAcenter : Subgroup.center A = ⊥)
        (hcardZ : Nat.card (Subgroup.center N) = 3)
        (hcardN : Nat.card N = 12737088)
        (j : Q →* A) (hj : Function.Injective j)
        (eQ : Q ≃* PSL13)
        (C13 : UniversalPerfectCentralCover SL13 Q)
        (hC13 : C13.projection = coordinateMap eQ)
        (hcardC13 : Nat.card C13.projection.ker = 2)
        (rho : OrdinaryIrreducibleCharacter N)
        (hfaithful : Function.Injective rho.representation)
        (hinvert : ∀ a : MulAut N, a ∉ innerAutomorphisms N →
          ∀ z : Subgroup.center N, a (z : N) = (z : N)⁻¹)
        (htableNon189 : rho.degree ≠ 189 → rho.field = cyclotomicField 3)
        (htable189 : rho.degree = 189 → rho.field = cyclotomicField 3 ⊔
          IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)})
        (hGauss13 : (1 / 2 : ℂ) *
          (∑ i ∈ Finset.Icc 1 12, FiniteAdditiveCharacterFieldR2.root 13 ^ (i ^ 2)) =
            ((Real.sqrt 13 : ℂ) - 1) / 2)
        (hN : BrauerRealisationInput N)
        (hZ : BrauerRealisationInput (Subgroup.center N))
        (hH : BrauerRealisationInput (((borel eQ).map j).comap C_N.projection)),
        ∃ P : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer,
          P.ambient = N ∧
          ((rho.degree = 189 ∧ P.pair.alpha.degree = 6 ∧
              P.pair.alpha.field = cyclotomicField 3 ⊔
                IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}) ∨
            (rho.degree ≠ 189 ∧ HEq P.lower (Subgroup.center N) ∧
              P.pair.alpha.degree = 1 ∧ P.pair.alpha.field = cyclotomicField 3))
    )) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    for e in #[expected,info.type] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean closed expected/public TYPE"
    unless (← isDefEq (← inferType expected) (mkSort .zero)) do
      throwError "Full expected result is not a proposition"
    unless (← isDefEq info.type expected) do
      throwError "Complete original input/result contract changed"
    logInfo "FEIT_COMPLETE_PUBLIC_TYPE_PASS actualCover=true sameRho=true noHBorelInput=true"
    forallTelescope info.type fun xs result => do
      unless xs.size == 27 do throwError "Expected 27 original foralls, got {xs.size}"
      let named ← xs.mapM fun x => do
        let decl ← x.fvarId!.getDecl
        pure (decl.userName,x)
      let required := #[`N,`A,`Q,`C_N,`hAcenter,`hcardZ,`hcardN,`j,`hj,
        `eQ,`C13,`hC13,`hcardC13,`rho,`hfaithful,`hinvert,`htableNon189,
        `htable189,`hGauss13,`hN,`hZ,`hH]
      for name in required do
        unless named.any (fun item => item.1 == name) do throwError "Missing input {name}"
      if named.any (fun item => item.1 == `hBorel) then throwError "Borel outcome premise returned"
      for x in xs do
        let decl ← x.fvarId!.getDecl
        logInfo m!"FEIT_DOMAIN {decl.userName} {repr decl.binderInfo}: {decl.type}"
      let result ← instantiateMVars result
      if result.hasSorry || result.hasSyntheticSorry || result.hasMVar || result.hasLooseBVars then
        throwError "Unclean opened result"
      let lctx ← getLCtx
      if (result.find? fun e => match e with | .fvar id => !lctx.contains id | _ => false).isSome then
        throwError "Foreign local in result"
      logInfo m!"FEIT_RESULT {result}"
      logInfo m!"FEIT_COUNTS foralls={xs.size} namedInputs={required.size} lets=0"

-- Reuse the previous complete parent audits; print exact cached contracts and
-- check all ten raw TYPE/VALUE flags. No imported VALUE is unfolded here.
run_cmd do
  let providers := #[
    `Feit.UniversalPerfectCentralCover.center_eq_projection_kernel,
    `Feit.CoverThreeG23OriginalBorelProductR69.original_borel_product,
    `Feit.CoverThreeG23OriginalBorelInducedR69.borel_card,
    `Feit.CoverThreeG23OriginalBorelInducedR69.mu,
    `Feit.CoverThreeG23OriginalBorelInducedR69.mu_degree,
    `Feit.CoverThreeG23OriginalBorelPeriodR69.period13,
    `Feit.CoverThreeG23OriginalBorelPeriodR69.period13_gauss,
    `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_values,
    `Feit.CoverThreeG23OriginalBorelPeriodR69.mu_period_attained,
    `Feit.CoverThreeG23SameFaithfulR68.original_faithful]
  for target in providers do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing cached VALUE"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached provider"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean cached provider {target}"
    logInfo m!"FEIT_CACHED_TYPE {target}: {info.type}"
    logInfo m!"FEIT_CACHED_FLAGS {target} all10False=true"
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.CoverThreeG23ConstructedFaithfulR69
    | throwError "Missing owned scan module"
  let some data := env.header.moduleData[idx.toNat]?
    | throwError "Missing owned scan inventory"
  let mut pending : List Expr := []
  for target in data.constNames do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing owned scan VALUE"
    pending := value :: pending
  let mut visited : Std.HashSet ExprStructEq := {}
  let mut found : Array Name := #[]
  let mut count : Nat := 0
  for _ in [:32768] do
    if found.size == providers.size then break
    match pending with
    | [] => break
    | e :: rest =>
      pending := rest
      count := count+1
      let key : ExprStructEq := ⟨e⟩
      if visited.contains key then continue
      visited := visited.insert key
      for provider in providers do
        if e.isConstOf provider && !found.contains provider then found := found.push provider
      match e with
      | .app f a => pending := f :: a :: pending
      | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
      | .letE _ t v b _ => pending := v :: b :: t :: pending
      | .mdata _ b | .proj _ _ b => pending := b :: pending
      | _ => pure ()
  for provider in providers do
    unless found.contains provider do throwError "Required provider absent-or-cut {provider}"
  logInfo m!"FEIT_PROVIDER_PASS providers={found} rawPops={count} pending={pending.length} sharedMaximum=32768 positiveOnly=true"

-- Exact selected argument comparisons in the same opened public context.
-- Other argument positions are covered by the full source/TYPE review, not
-- claimed independently reconstructed by this bounded raw-application check.
run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.CoverThreeG23ConstructedFaithfulR69.original_faithful
    let some value := info.value? (allowOpaque := true) | throwError "Missing public proof"
    lambdaTelescope value fun xs body => do
      unless xs.size == 27 do throwError "Unexpected public outer lambda count"
      let named ← xs.mapM fun x => do
        let decl ← x.fvarId!.getDecl
        pure (decl.userName,x)
      let find (name : Name) : MetaM Expr := do
        let some pair := named.find? (fun item => item.1 == name)
          | throwError "Missing public proof parameter {name}"
        pure pair.2
      let originalN ← find `N
      let originalA ← find `A
      let originalQ ← find `Q
      let originalCN ← find `C_N
      let originalJ ← find `j
      let originalEQ ← find `eQ
      let originalC13 ← find `C13
      let originalRho ← find `rho
      let originalGauss ← find `hGauss13
      let originalPi ← mkAppM ``Feit.UniversalPerfectCentralCover.projection #[originalCN]
      let originalD ← mkAppM ``Feit.CoverThreeG23OriginalBorelSquareActionR69.borel #[originalEQ]
      let originalDCarrier ← mkAppM ``Subtype #[← mkAppM ``SetLike.coe #[originalD]]
      let requirements : Array (Name × Nat × Array (Nat × Expr)) := #[
        (`Feit.CoverThreeG23OriginalBorelProductR69.original_borel_product,17,
          #[(0,originalN),(1,originalA),(2,originalQ),(8,originalPi),
            (12,originalJ),(14,originalC13),(16,originalD)]),
        (`Feit.CoverThreeG23SameFaithfulR68.original_faithful,18,
          #[(0,originalN),(1,originalDCarrier),(7,originalRho)]),
        (`Feit.CoverThreeG23OriginalBorelPeriodR69.period13_gauss,1,
          #[(0,originalGauss)]),
        (`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_values,3,
          #[(0,originalQ),(2,originalEQ)]),
        (`Feit.CoverThreeG23OriginalBorelPeriodR69.mu_period_attained,3,
          #[(0,originalQ),(2,originalEQ)]),
        (`Feit.CoverThreeG23OriginalBorelInducedR69.borel_card,3,
          #[(0,originalQ),(2,originalEQ)])]
      let mut pending := [body]
      let mut visited : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut count : Nat := 0
      for _ in [:32768] do
        if found.size == requirements.size then break
        match pending with
        | [] => break
        | e :: rest =>
          pending := rest
          count := count+1
          let key : ExprStructEq := ⟨e⟩
          if visited.contains key then continue
          visited := visited.insert key
          for (provider,arity,slots) in requirements do
            if e.isAppOfArity provider arity && !found.contains provider then
              let args := e.getAppArgs
              for (slot,expected) in slots do
                let actual := args[slot]!
                if actual.hasLooseBVars || actual.hasMVar then
                  throwError "Selected provider argument is not in the saved public context"
                unless (← isDefEq actual expected) do
                  throwError "SAME-object argument differs {provider} slot={slot}"
              found := found.push provider
              logInfo m!"FEIT_SAME_OBJECT_EDGE {provider} arity={arity} checkedSlots={slots.map Prod.fst}"
          match e with
          | .app f a => pending := f :: a :: pending
          | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
          | .letE _ t v b _ => pending := v :: b :: t :: pending
          | .mdata _ b | .proj _ _ b => pending := b :: pending
          | _ => pure ()
      for (provider,_,_) in requirements do
        unless found.contains provider do throwError "SAME-object application absent-or-cut {provider}"
      logInfo m!"FEIT_SAME_OBJECT_PASS edges={found.size} rawPops={count} pending={pending.length} maximum=32768"

