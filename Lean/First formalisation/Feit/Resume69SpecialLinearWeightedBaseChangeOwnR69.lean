import Feit.AxiomGate
import Feit.SpecialLinearWeightedBaseChangeR69

/-! Independent full contracts for the SAME weighted coordinate equivalence,
naturality and matrix diagram. Rigid stored universe parameters are aligned
explicitly; quotations with an unrelated rigid universe are not used. -/
open Lean Meta Elab Command
open Feit
open scoped TensorProduct
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Resume69WeightedBaseChangeAudit
universe u

def expectedEquiv : Type (u+1) :=
  ∀ (I F L : Type u) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ),
    (L ⊗[F] SpecialLinearCentralizerCoordinateR6.SpecialRing F I w) ≃ₐ[L]
      SpecialLinearCentralizerCoordinateR6.SpecialRing L I w

def expectedNaturality : Prop :=
  ∀ (I F L : Type u) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ)
    (A : Type u) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]
    (B : Type u) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
    (f : (L ⊗[F] SpecialLinearCentralizerCoordinateR6.SpecialRing F I w) →ₐ[L] A)
    (g : A →ₐ[L] B),
    SpecialLinearWeightedBaseChangeR69.homEquiv I F L w B (g.comp f) =
      g.comp (SpecialLinearWeightedBaseChangeR69.homEquiv I F L w A f)

def expectedDiagram : Prop :=
  ∀ (I F L : Type u) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ)
    (A : Type u) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]
    (f : SpecialLinearCentralizerCoordinateR6.SpecialRing L I w →ₐ[L] A),
    SpecialLinearCentralizerCoordinateR6.toSpecial F I w
      ((AlgHom.liftEquiv F L (SpecialLinearCentralizerCoordinateR6.SpecialRing F I w) A).symm
        (f.comp (SpecialLinearWeightedBaseChangeR69.equiv I F L w).toAlgHom)) =
      SpecialLinearCentralizerCoordinateR6.toSpecial L I w f

noncomputable def expectedHomEquiv :=
  fun (I F L : Type u) [Fintype I] [DecidableEq I]
    [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ)
    (A : Type u) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A] =>
    (((AlgHom.liftEquiv F L (SpecialLinearCentralizerCoordinateR6.SpecialRing F I w) A).symm.trans
      (SpecialLinearCentralizerCoordinateR6.coordinateEquiv F I w)).trans
        (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L I w).symm)
end Resume69WeightedBaseChangeAudit

run_cmd do
  liftTermElabM do
    for (target, expectedName) in #[
        (``SpecialLinearWeightedBaseChangeR69.equiv, ``Resume69WeightedBaseChangeAudit.expectedEquiv),
        (``SpecialLinearWeightedBaseChangeR69.homEquiv_natural, ``Resume69WeightedBaseChangeAudit.expectedNaturality),
        (``SpecialLinearWeightedBaseChangeR69.points_diagram, ``Resume69WeightedBaseChangeAudit.expectedDiagram)] do
      let info ← getConstInfo target
      let .defnInfo expectedInfo ← getConstInfo expectedName
        | throwError "Missing independent expected contract"
      unless info.levelParams.length == 1 && expectedInfo.levelParams.length == 1 do
        throwError "Unexpected universe arity"
      let expected := expectedInfo.value.instantiateLevelParams expectedInfo.levelParams
        (info.levelParams.map Level.param)
      for e in #[info.type, expected] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean full contract before comparison"
      Meta.check expected
      unless (← isDefEq info.type expected) do throwError "Full independent contract differs: {target}"
      for e in #[(← instantiateMVars info.type), (← instantiateMVars expected)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean full contract after comparison"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"

-- Hard equality to an independent SAME-map composite, replacing two raw-name obligations.
run_cmd do
  liftTermElabM do
    let info ← getConstInfo ``SpecialLinearWeightedBaseChangeR69.homEquiv
    let .defnInfo actualInfo := info | throwError "Expected stored homEquiv definition"
    let expectedConst ← getConstInfo ``Resume69WeightedBaseChangeAudit.expectedHomEquiv
    let .defnInfo expectedInfo := expectedConst | throwError "Missing independent expected VALUE"
    if info.isUnsafe || info.isPartial || expectedConst.isUnsafe || expectedConst.isPartial then
      throwError "Unsafe/partial SAME-map definition"
    unless actualInfo.levelParams.length == 1 && expectedInfo.levelParams.length == 1 do
      throwError "Unexpected SAME-map universe arity"
    let actual := actualInfo.value
    let levels := actualInfo.levelParams.map Level.param
    let expected := expectedInfo.value.instantiateLevelParams expectedInfo.levelParams levels
    let expectedType := expectedInfo.type.instantiateLevelParams expectedInfo.levelParams levels
    for e in #[actual,expected,info.type,expectedType] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean SAME-map expression before checking"
    Meta.check actual
    Meta.check expected
    let actualType ← inferType actual
    let inferredExpectedType ← inferType expected
    for e in #[actualType,inferredExpectedType] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inferred SAME-map type"
    unless (← isDefEq actualType info.type) &&
        (← isDefEq inferredExpectedType expectedType) &&
        (← isDefEq info.type expectedType) do
      throwError "SAME-map full inferred/stored types differ"
    unless (← isDefEq actual expected) do throwError "Whole SAME-map VALUE differs"
    for e in #[actual,expected,info.type,expectedType,actualType,inferredExpectedType] do
      let e ← instantiateMVars e
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean SAME-map expression after comparison"
    logInfo "FEIT_EXACT_SAME_MAP_VALUE_PASS homEquiv full14binder composite"
    for (label,e) in #[("ACTUAL_VALUE",actual),("EXPECTED_VALUE",expected),
        ("ACTUAL_TYPE",info.type),("EXPECTED_TYPE",expectedType)] do
      let rendered := (← ppExpr e).pretty
      if rendered.length > 65536 then throwError "SAME-map display exceeds65536chars"
      logInfo m!"FEIT_SAME_MAP_{label}: {rendered}"
      logInfo m!"FEIT_SAME_MAP_DISPLAY {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"

run_cmd do
  liftTermElabM do
    let selected := #[``SpecialLinearWeightedBaseChangeR69.BaseRing,
      ``SpecialLinearWeightedBaseChangeR69.restrict,
      ``SpecialLinearWeightedBaseChangeR69.homEquiv,
      ``SpecialLinearWeightedBaseChangeR69.homEquiv_points,
      ``SpecialLinearWeightedBaseChangeR69.restrict_comp,
      ``SpecialLinearWeightedBaseChangeR69.homEquiv_natural,
      ``SpecialLinearWeightedBaseChangeR69.equiv,
      ``SpecialLinearWeightedBaseChangeR69.homEquiv_equiv,
      ``SpecialLinearWeightedBaseChangeR69.homEquiv_precompose,
      ``SpecialLinearWeightedBaseChangeR69.points_diagram]
    for target in selected do
      let info ← getConstInfo target
      if info.isUnsafe || info.isPartial || info.levelParams.length != 1 then
        throwError "Selected safety/universe contract differs"
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
      match info with
      | .defnInfo _ | .thmInfo _ => pure ()
      | _ => throwError "Unexpected selected kind"
      for e in #[info.type, value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected expression"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      for (label,e) in #[("TYPE",info.type),("VALUE",value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 65536 then throwError "Selected display exceeds65536chars"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY_LIMIT {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
      forallTelescope info.type fun xs result => do
        for (x,i) in xs.toList.zipIdx do
          let decl ← getFVarLocalDecl x
          logInfo m!"FEIT_DOMAIN {target} {i} {decl.userName}: {decl.type}"
        logInfo m!"FEIT_RESULT {target} domains={xs.size}: {result}"

feit_assert_module_axioms Feit.SpecialLinearWeightedBaseChangeR69

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.SpecialLinearWeightedBaseChangeR69
    | throwError "Missing owned module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data"
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial inventory declaration"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
    match info with
    | .defnInfo _ | .thmInfo _ => pure ()
    | _ => throwError "Unexpected inventory kind"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory expression"
    logInfo m!"FEIT_INVENTORY {target}: {info.type}"
    logInfo m!"FEIT_INVENTORY_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_INVENTORY_TOTAL {data.constNames.size}"
  logInfo "FEIT_PROOF_PROVENANCE_NON_GATING points_diagram: prior homEquiv_points=ABSENT_OR_CUT_UNRESOLVED; homEquiv_precompose=NOT_ASSESSED; companion=work/resume69/typea/type-a-coordinate-proof-name-provenance-companion-v1.json#sha256=2331e4e18c0852461a92235e6e1a317bd3325a5660a8649e8f067a4c2cc168da"
  for (target, providers) in #[
      (``SpecialLinearWeightedBaseChangeR69.equiv, #[``TowerAlgHomRepresentabilityR7.equiv])] do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing provider VALUE"
    let mut pending := [value]
    let mut seen : Array Name := #[]
    let mut count : Nat := 0
    for _ in [:8192] do
      if providers.all (fun n => seen.contains n) then break
      match pending with
      | [] => break
      | e :: rest =>
        pending := rest
        count := count+1
        match e with
        | .const n _ => if !seen.contains n then seen := seen.push n
        | .app f a => pending := f :: a :: pending
        | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
        | .letE _ t v b _ => pending := v :: b :: t :: pending
        | .mdata _ b | .proj _ _ b => pending := b :: pending
        | _ => pure ()
    for provider in providers do
      unless seen.contains provider do throwError "Required positive provider absent: {target}:{provider}"
      logInfo m!"FEIT_PROVIDER {target}:{provider} nodes={count} pending={pending.length} positiveOnly=true"
