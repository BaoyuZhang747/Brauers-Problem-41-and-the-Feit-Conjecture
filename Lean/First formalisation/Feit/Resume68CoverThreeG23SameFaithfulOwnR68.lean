import Feit.AxiomGate
import Feit.CoverThreeG23SameFaithfulR68

/-! Focused audit of the original faithful degree selector. The expected
predicates reproduce the entire result and conditional raw Borel domain.
The stored proof is inspected directly for both fully applied parent edges,
with the same G/rho (and B in the degree189 branch). No imported proof is
unfolded by the edge scan. Runtime counts and printed completeness remain
questions for the actual audit; source review is not a native result. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

namespace Feit.Resume68CoverThreeG23SameFaithfulOwnR68

private def expectedResult (G : Type*) [Group G]
    (rho : OrdinaryIrreducibleCharacter G) : Prop :=
  ∃ P : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
    P.ambient = G ∧
    ((rho.degree = 189 ∧ P.pair.alpha.degree = 6 ∧
        P.pair.alpha.field = cyclotomicField 3 ⊔
          IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}) ∨
      (rho.degree ≠ 189 ∧ HEq P.lower (Subgroup.center G) ∧
        P.pair.alpha.degree = 1 ∧ P.pair.alpha.field = cyclotomicField 3))

private def expectedBorel (G B : Type*) [Group G] [Finite G]
    [Group B] [Finite B] (rho : OrdinaryIrreducibleCharacter G) : Prop :=
  rho.degree = 189 →
    ∃ (H : Subgroup G) (hZ : Subgroup.center G ≤ H)
      (e : H ≃* Subgroup.center G × B)
      (mu : OrdinaryIrreducibleCharacter B) (t : ℂ),
      (∀ z : Subgroup.center G, e ⟨z, hZ z.property⟩ = (z, 1)) ∧
      mu.character 1 = 6 ∧
      2 * t + 1 = (Real.sqrt 13 : ℂ) ∧
      (∀ b, mu.character b = 6 ∨ mu.character b = 0 ∨
        mu.character b = t ∨ mu.character b = -1 - t) ∧
      (∃ b, mu.character b = t) ∧ BrauerRealisationInput H

run_cmd do
  let declarations := #[
    `Feit.CoverThreeG23SameFaithfulR68.original_faithful,
    ``expectedResult, ``expectedBorel]
  for declaration in declarations do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected stored value {declaration}"
    let axioms ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {axioms}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar &&
        !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected expression has placeholder/free variable {declaration}"
    liftTermElabM <| withOptions (fun o => o.setBool `pp.explicit false) do
      logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"

feit_assert_module_axioms Feit.CoverThreeG23SameFaithfulR68
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23SameFaithfulR68.original_faithful
feit_report_type Feit.CoverThreeG23SameFaithfulR68.original_faithful
#print Feit.CoverThreeG23SameFaithfulR68.original_faithful

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.CoverThreeG23SameFaithfulR68.original_faithful
    forallTelescope info.type fun hypotheses conclusion => do
      unless hypotheses.size == 18 do
        throwError "Unexpected faithful selector public count {hypotheses.size}"
      let named ← hypotheses.mapM fun hypothesis => do
        let localDecl ← hypothesis.fvarId!.getDecl
        pure (localDecl.userName, hypothesis)
      let find (name : Name) : MetaM Expr := do
        let some item := named.find? (fun item => item.1 == name)
          | throwError "Missing original selector input {name}"
        pure item.2
      for name in #[`G, `B, `rho, `hfaithful, `hcardZ, `hcardG, `hinvert,
          `htableNon189, `htable189, `hcardB, `hBorel, `hG, `hZ] do
        discard <| find name
      let originalG ← find `G
      let originalB ← find `B
      let originalRho ← find `rho
      let expected ← mkAppM ``expectedResult #[originalG, originalRho]
      unless ← isDefEq conclusion expected do
        throwError "Whole SAME-rho/full-stabilizer/branch-field result changed"
      let expectedRaw ← mkAppM ``expectedBorel #[originalG, originalB, originalRho]
      unless ← isDefEq (← inferType (← find `hBorel)) expectedRaw do
        throwError "Conditional literal Borel input changed"
      withOptions (fun o => o.setBool `pp.explicit false) do
        for hypothesis in hypotheses do
          let localDecl ← hypothesis.fvarId!.getDecl
          logInfo m!"FEIT_ORIGINAL_DOMAIN {localDecl.userName}: {localDecl.type}"
        logInfo m!"FEIT_ORIGINAL_RESULT {conclusion}"
      logInfo "FEIT_EXACT_ORIGINAL_RESULT true SAME_G_RHO_FULL_STABILIZER_BOTH_FIELDS=true RAW_BOREL=true expectedForalls=18 namedInputs=13"

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.CoverThreeG23SameFaithfulR68.original_faithful
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selector proof for direct parent check"
    lambdaTelescope value fun inputs body => do
      unless inputs.size == 18 do
        throwError "Unexpected stored outer lambda count {inputs.size}"
      let named ← inputs.mapM fun input => do
        let localDecl ← input.fvarId!.getDecl
        pure (localDecl.userName, input)
      let find (name : Name) : MetaM Expr := do
        let some item := named.find? (fun item => item.1 == name)
          | throwError "Missing stored original parameter {name}"
        pure item.2
      let originalG ← find `G
      let originalB ← find `B
      let originalRho ← find `rho
      let providers : Array (Name × Nat × Nat) := #[
        (`Feit.CoverThreeG23CentralR35.original_non189, 13, 4),
        (`Feit.CoverThreeG23BorelR35.original_189, 27, 7)]
      for (provider, arity, rhoIndex) in providers do
        let providerInfo ← getConstInfo provider
        let some providerValue := providerInfo.value? (allowOpaque := true)
          | throwError "Missing cached parent value {provider}"
        unless !providerInfo.type.hasSorry && !providerInfo.type.hasSyntheticSorry &&
            !providerInfo.type.hasMVar && !providerInfo.type.hasFVar &&
            !providerValue.hasSorry && !providerValue.hasSyntheticSorry &&
            !providerValue.hasMVar && !providerValue.hasFVar do
          throwError "Cached parent expression has placeholder/free variable {provider}"
        forallTelescope providerInfo.type fun parameters _ => do
          unless parameters.size == arity do
            throwError "Cached parent arity changed {provider}: {parameters.size}"
          unless (← parameters[0]!.fvarId!.getDecl).userName == `G &&
              (← parameters[rhoIndex]!.fvarId!.getDecl).userName == `rho do
            throwError "Cached parent G/rho positions changed {provider}"
          if rhoIndex == 7 then
            unless (← parameters[1]!.fvarId!.getDecl).userName == `B do
              throwError "Cached Borel parent B position changed"
        let some call := body.find? (fun expression => expression.isAppOfArity provider arity)
          | throwError "Missing direct fully applied stored parent edge {provider}"
        let arguments := call.getAppArgs
        unless ← isDefEq arguments[0]! originalG do
          throwError "Stored parent edge uses a different G {provider}"
        unless ← isDefEq arguments[rhoIndex]! originalRho do
          throwError "Stored parent edge uses a different rho {provider}"
        if rhoIndex == 7 then
          unless ← isDefEq arguments[1]! originalB do
            throwError "Stored Borel edge uses a different B"
        logInfo m!"FEIT_CACHED_PARENT_TYPE {provider}: {providerInfo.type}"
        logInfo m!"FEIT_CACHED_PARENT_FLAGS {provider} allEightFalse=true"
        logInfo m!"FEIT_STORED_PARENT_EDGE {provider} arity={arity} SAME_G_RHO=true"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.CoverThreeG23SameFaithfulR68
  let some moduleIndex := env.getModuleIdx? moduleName
    | throwError "Missing faithful selector inventory module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing faithful selector module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Inventory TYPE has placeholder/free variable {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Inventory VALUE has placeholder/free variable {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "type"
    logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"

end Feit.Resume68CoverThreeG23SameFaithfulOwnR68
