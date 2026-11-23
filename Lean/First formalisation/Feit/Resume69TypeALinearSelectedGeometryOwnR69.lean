import Feit.AxiomGate
import Feit.TypeALinearSelectedGeometryR69

/-! Exact original Geometry constructor audit. The expected selected type is
built from the independently accepted original Geometry parameter telescope
and exactly five of its eight constructor fields. Qc/Tc/hReduced must not
appear as new parameters. All selected/generated values retain ordinary
closedness/axiom checks. Positive bounded provider edges do not prove argument
identity; source plus actual constructor/output review remains mandatory. -/
open Lean Meta Elab Command
open Feit CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.proofs true
set_option pp.deepTerms false

-- The source's local finite-limit instances are not exported by its source module.
local instance ownOverFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance ownGroupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

run_cmd do
  liftTermElabM do
    let .inductInfo geometry ← getConstInfo ``TypeALinearNoGraphRawInputR46.Geometry
      | throwError "Expected original Geometry structure"
    let .ctorInfo ctor ← getConstInfo ``TypeALinearNoGraphRawInputR46.Geometry.mk
      | throwError "Expected original Geometry constructor"
    unless geometry.levelParams.isEmpty && ctor.levelParams.isEmpty && ctor.numFields == 8 do
      throwError "Original Geometry universe/field contract changed"
    let expectedSelected ← forallTelescope geometry.type fun originalArgs _ => do
      unless originalArgs.size == geometry.numParams && ctor.numParams == geometry.numParams do
        throwError "Original Geometry parameter arity changed"
      let originalResult := mkAppN (mkConst geometry.name) originalArgs
      let ctorTail ← inferType (mkAppN (mkConst ctor.name) originalArgs)
      forallTelescope ctorTail fun fields ctorResult => do
        unless fields.size == 8 do throwError "Original Geometry needs exactly8 fields"
        for (field, expectedName) in fields.zip #[`hQuotient, `Qc, `Tc, `hProduct,
            `hReduced, `hOrbit, `C, `ell] do
          let decl ← getFVarLocalDecl field
          unless decl.userName == expectedName do
            throwError "Original Geometry field order/name changed: {decl.userName}"
        unless (← isDefEq ctorResult originalResult) do
          throwError "Original constructor has wrong result"
        let retained := #[fields[0]!, fields[3]!, fields[5]!, fields[6]!, fields[7]!]
        mkForallFVars (originalArgs ++ retained) originalResult
    let expectedConstant ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
        (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
        (k : ℕ) (b : Bool) (e : Equiv.Perm I)
        (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ)
        (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L),
        AlgebraicHomogeneousQuotientStatementR8.QuotientData L
          (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
          (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L I w b e r)
          (ConstantSkewSpecialLinearLangR8.constantInclusion L I p w k b e Y C0 r))) none
    let expectedImage ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
        (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
        (k : ℕ) (b : Bool) (e : Equiv.Perm I)
        (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ)
        (sigma : Aut (ConstantSkewSpecialLinearLangR8.ambient L I))
        (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L),
        AlgebraicHomogeneousQuotientStatementR8.QuotientData L
          (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
          (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L I w b e r)
          (ConstantSkewSpecialLinearLangR8.imageInclusion L I p w k b e Y C0 r sigma))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0) in #[
        (``TypeALinearSelectedGeometryR69.QuotientConstruction.constantQuotient, expectedConstant),
        (``TypeALinearSelectedGeometryR69.QuotientConstruction.imageQuotient, expectedImage),
        (``TypeALinearSelectedGeometryR69.selectedGeometry, expectedSelected)] do
      let selectedInfo ← getConstInfo target
      if selectedInfo.isUnsafe || selectedInfo.isPartial then
        throwError "Unsafe or partial selected definition {target}"
      let .defnInfo info := selectedInfo | throwError "Expected authored definition {target}"
      unless info.levelParams.isEmpty do throwError "Unexpected universe parameters {target}"
      let expected ← instantiateMVars expected0
      for e in #[expected, info.type, info.value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean/open contract/value {target}"
      unless (← isDefEq info.type expected) do throwError "Wrong exact original contract {target}"
      let expectedAfter ← instantiateMVars expected
      if expectedAfter.hasMVar || expectedAfter.hasFVar || expectedAfter.hasLooseBVars then
        throwError "Post-comparison expected contract remains open {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={info.value.hasSorry} valueSynthetic={info.value.hasSyntheticSorry} valueMVar={info.value.hasMVar} valueFVar={info.value.hasFVar} valueLoose={info.value.hasLooseBVars}"
      for (label, e) in #[("TYPE", info.type), ("VALUE", info.value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 150000 then throwError "Selected display exceeds150000chars {target}"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY_LIMIT {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
    let selectedName := ``TypeALinearSelectedGeometryR69.selectedGeometry
    let selectedInfo ← getConstInfo selectedName
    forallTelescope selectedInfo.type fun xs result => do
      unless xs.size == geometry.numParams + 5 do throwError "Extra original/derived Geometry input"
      let orig := xs.extract 0 geometry.numParams
      unless (← isDefEq result (mkAppN (mkConst geometry.name) orig)) do
        throwError "Wrong SAME original Geometry application"
      let applied := mkAppN (mkConst selectedName) xs
      let built ← withTransparency .all <| whnf applied
      unless built.isAppOfArity ctor.name (geometry.numParams + 8) do
        throwError "Selected value does not reduce to exact original Geometry constructor"
      let args := built.getAppArgs
      for i in [:geometry.numParams] do
        unless (← isDefEq args[i]! orig[i]!) do throwError "Different original parameter at{i}"
      for (fieldIndex, retainedIndex) in #[(0,0), (3,1), (5,2), (6,3), (7,4)] do
        unless (← isDefEq args[geometry.numParams + fieldIndex]!
            xs[geometry.numParams + retainedIndex]!) do
          throwError "Wrong retained Geometry field {fieldIndex}"
      for (i,x) in xs.toList.zipIdx do
        let decl ← getFVarLocalDecl i
        logInfo m!"FEIT_DOMAIN {x} {decl.userName}: {decl.type}"
      for (fieldIndex, label) in #[(1,"Qc"), (2,"Tc"), (4,"hReduced")] do
        let fieldValue := args[geometry.numParams + fieldIndex]!
        logInfo m!"FEIT_DERIVED_FIELD {label}: {fieldValue}"
        logInfo m!"FEIT_DERIVED_FIELD_TYPE {label}: {← inferType fieldValue}"
      logInfo m!"FEIT_ORIGINAL_RESULT originalParams={geometry.numParams} retainedFields=5 derivedFields=3: {result}"

feit_assert_module_axioms Feit.TypeALinearSelectedGeometryR69

run_cmd do
  let env ← getEnv
  let some moduleIndex := env.getModuleIdx? `Feit.TypeALinearSelectedGeometryR69
    | throwError "Missing owned module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing owned module data"
  for target in moduleData.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial owned declaration {target}"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE {target}"
    match info with
    | .thmInfo _ | .defnInfo _ => pure ()
    | _ => throwError "Unexpected owned declaration kind {target}"
    for e in #[info.type, value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean owned expression {target}"
    logInfo m!"FEIT_INVENTORY {target}: {info.type}"
    logInfo m!"FEIT_INVENTORY_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
  logInfo m!"FEIT_INVENTORY_TOTAL {moduleData.constNames.size}"
  for (target, providers) in #[
      (``TypeALinearSelectedGeometryR69.QuotientConstruction.constantQuotient, #[
        ``ConstantSkewSpecialLinearLangR8.constantInclusion_closed,
        ``GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType,
        ``GroupSchemeFiniteProductGeometryR8.quasiCompact]),
      (``TypeALinearSelectedGeometryR69.QuotientConstruction.imageQuotient, #[
        ``ConstantSkewSpecialLinearLangR8.imageInclusion_closed,
        ``GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType,
        ``GroupSchemeFiniteProductGeometryR8.quasiCompact]),
      (``TypeALinearSelectedGeometryR69.selectedGeometry, #[
        ``TypeALinearSelectedGeometryR69.QuotientConstruction.constantQuotient,
        ``TypeALinearSelectedGeometryR69.QuotientConstruction.imageQuotient,
        ``SpecialLinearFiniteProductIntegralR8.product_reduced])] do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
    let mut pending := [value]
    let mut visited : Std.HashSet ExprStructEq := {}
    let mut expanded : Array Name := #[]
    let mut seen : Array Name := #[]
    let mut count : Nat := 0
    for _ in [:65536] do
      if providers.all (fun n => seen.contains n) then break
      match pending with
      | [] => break
      | e :: rest =>
        pending := rest
        count := count+1
        let key : ExprStructEq := ⟨e⟩
        if visited.contains key then continue
        visited := visited.insert key
        match e with
        | .const n _ =>
          if !seen.contains n then seen := seen.push n
          if moduleData.constNames.contains n && !expanded.contains n then
            if expanded.size >= 32 then throwError "Owned-provider expansion exceeds32"
            expanded := expanded.push n
            let ci ← getConstInfo n
            if let some v := ci.value? (allowOpaque := true) then pending := v :: pending
        | .app f a => pending := f :: a :: pending
        | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
        | .letE _ t v b _ => pending := v :: b :: t :: pending
        | .mdata _ b | .proj _ _ b => pending := b :: pending
        | _ => pure ()
    for provider in providers do
      unless seen.contains provider do throwError "Missing required positive provider {target}:{provider}"
      logInfo m!"FEIT_PROVIDER {target}: {provider} nodes={count} pending={pending.length} ownedExpanded={expanded.size} positiveOnly=true"
