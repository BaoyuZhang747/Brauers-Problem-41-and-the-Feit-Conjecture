import Feit.AxiomGate
import Feit.OddDOriginalY0CharacterFixedFactorsR69

/-! Fresh complete-contract audit for the two small character-fixing proofs.
Expected propositions are comparison data only, not mathematical assumptions.
Raw provider occurrence does not substitute for mathematical source review. -/
open Lean Meta Elab Command Feit
open Feit.IsotypicStabilizerTraceR2
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
noncomputable section
namespace Feit.Resume69OddDOriginalY0CharacterFixedFactorsOwnR69

private def expectedPairing
    {A V : Type} [Group A] [Finite A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ A V) (U : Subgroup A) (theta : Irr U)
    (hdegree : theta.degree = 1)
    (hline : Module.finrank ℂ (space R U theta) = 1) : Prop :=
    characterInnerProduct (theta : U → ℂ) (R.character ∘ U.subtype) = 1

private def expectedFactors
    {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (rho : Irr G) (chi : Irr N)
    (hchi : Irr.LiesAbove N.subtype chi rho)
    (U : Subgroup N) (theta : Irr U) (hdegree : theta.degree = 1)
    (hrhoLine : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U theta) = 1)
    (hchiLine : Module.finrank ℂ (space chi.realization.representation U theta) = 1)
    (alpha : MulAut N) (hAlpha : Irr.automorphism alpha chi = chi)
    (aReg : G) (bPair : EmbeddedPairAutomorphismsR3.pairStabilizer U theta)
    (hfactor : alpha = MulAut.conjNormal aReg * (bPair : MulAut N)) : Prop :=
    Irr.automorphism (MulAut.conjNormal aReg) chi = chi ∧
    Irr.automorphism (bPair : MulAut N) chi = chi

feit_assert_module_axioms Feit.OddDOriginalY0CharacterFixedFactorsR69
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0CharacterFixedFactorsR69.pairing_one_of_line
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0CharacterFixedFactorsR69.character_fixed_factors

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0CharacterFixedFactorsR69
    let env ← getEnv
    let some moduleIndex := env.getModuleIdx? ns | throwError "Missing exact new module"
    let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
    let rec propositionType (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => throwError "Expected proposition telescope exceeded64"
      | fuel+1 =>
        match e with
        | .lam n ty b bi => return .forallE n ty (← propositionType fuel b) bi
        | .mdata _ b => propositionType fuel b
        | .letE .. => throwError "Unexpected expected-contract outer let"
        | _ => return e
    for (declaration, expectedName, expectedCount) in #[
        (ns ++ `pairing_one_of_line, ``expectedPairing, 12),
        (ns ++ `character_fixed_factors, ``expectedFactors, 18)] do
      unless data.constNames.contains declaration do throwError "Selected name outside actual module"
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected stored value"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
          !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar do throwError "Selected stored placeholder/free variable"
      let expected ← getConstInfo expectedName
      let some expectedValue := expected.value? (allowOpaque := true) | throwError "Missing expected contract"
      unless info.levelParams.isEmpty && expected.levelParams.isEmpty do
        throwError "Expected original Type0 contracts"
      let expectedType ← propositionType 64 expectedValue
      unless !expectedType.hasMVar && !expectedType.hasFVar do throwError "Unclosed expected TYPE"
      unless ← isDefEq info.type expectedType do throwError "Complete actual TYPE differs from exact contract"
      logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
      logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
      logInfo m!"FEIT_SELECTED_LEVELS {declaration}: {info.levelParams}"
      logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"
      forallTelescope info.type fun xs result => do
        unless xs.size == expectedCount do throwError "Unexpected binder count {declaration}: {xs.size}"
        for x in xs do logInfo m!"FEIT_DOMAIN {declaration}: {x}: {← inferType x}"
        logInfo m!"FEIT_RESULT {declaration}: {result}"
        logInfo m!"FEIT_COMPLETE_TYPE_PASS {declaration}: binders={xs.size}"

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0CharacterFixedFactorsR69
    let pairs := #[(ns ++ `pairing_one_of_line,
        #[`Feit.IsotypicStabilizerTraceR2.trace_eq_projector_trace,
          `Feit.IsotypicCharacterProjectorR2.trace_operator]),
      (ns ++ `character_fixed_factors,
        #[ns ++ `pairing_one_of_line,
          `Feit.Irr.automorphism_mul,
          `Feit.OrdinaryCliffordOrbitR3.pairing_conjugate,
          `Feit.OrdinarySelectedPairInertiaR6.pairing_automorphism,
          `Feit.IsotypicStabilizerTraceR2.finrank_space,
          `Feit.OddDOriginalProjectorLineR59.exists_unique_projector_line])]
    for (target,required) in pairs do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing provider root"
      let mut pending := #[value]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut popped : Nat := 0
      while !pending.isEmpty && found.size < required.size && popped < 65536 do
        let e := pending.back!
        pending := pending.pop
        popped := popped+1
        let key : ExprStructEq := ⟨e⟩
        if seen.contains key then continue
        seen := seen.insert key
        match e with
        | .const n _ => if required.contains n && !found.contains n then found := found.push n
        | .app f a => pending := pending.push a |>.push f
        | .lam _ t b _ | .forallE _ t b _ => pending := pending.push t |>.push b
        | .letE _ t v b _ => pending := pending.push t |>.push v |>.push b
        | .mdata _ b | .proj _ _ b => pending := pending.push b
        | _ => pure ()
      for n in required do
        unless found.contains n do
          throwError "Required direct edge absent-or-cut {target}->{n}; popped={popped}; pending={pending.size}"
      logInfo m!"FEIT_PROVIDER_EDGES {target}: {found}; popped={popped}"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.OddDOriginalY0CharacterFixedFactorsR69
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing inventory module"
  let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing inventory data"
  let mut count : Nat := 0
  for declaration in data.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE contains placeholder/free variable {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module VALUE contains placeholder/free variable {declaration}"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Mandatory stored value missing {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    count := count+1
  logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName} count={count}"

end Feit.Resume69OddDOriginalY0CharacterFixedFactorsOwnR69
