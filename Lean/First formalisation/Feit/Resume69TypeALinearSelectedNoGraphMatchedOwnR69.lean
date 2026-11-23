import Feit.AxiomGate
import Feit.TypeALinearSelectedNoGraphMatchedR69

/-! Reconstruct the expected original conclusion from accepted parent TYPES.
The selected Geometry is constructed, and the old Input constructor is opened
into its exact six published-input fields. Neither is a new outcome premise.
The retained hNonSingle/hBrauer domains and the old result remain unchanged.
All new stored declarations are audited; positive provider scans are bounded
occurrence evidence, not an exhaustive argument or dependency certificate. -/
open Lean Meta Elab Command
open Feit
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.proofs true
set_option pp.deepTerms false

run_cmd do
  liftTermElabM do
    let .defnInfo selected ← getConstInfo ``TypeALinearSelectedGeometryR69.selectedGeometry
      | throwError "Expected accepted selected Geometry definition"
    let .inductInfo geometry ← getConstInfo ``TypeALinearNoGraphRawInputR46.Geometry
      | throwError "Expected original Geometry structure"
    let .inductInfo inputInfo ← getConstInfo ``TypeALinearNoGraphRawInputR46.Input
      | throwError "Expected original Input structure"
    let .ctorInfo inputCtor ← getConstInfo ``TypeALinearNoGraphRawInputR46.Input.mk
      | throwError "Expected original Input constructor"
    let .thmInfo old ← getConstInfo ``TypeALinearNoGraphRawInputR46.original_matched_of_input
      | throwError "Expected original matched theorem"
    unless selected.levelParams.isEmpty && geometry.levelParams.isEmpty &&
        inputInfo.levelParams.isEmpty && inputCtor.levelParams.isEmpty &&
        old.levelParams.isEmpty && geometry.numParams == 54 && inputCtor.numFields == 6 do
      throwError "Original parent universe/arity contract changed"
    let expected ← forallTelescope selected.type fun xs geoResult => do
      unless xs.size == 59 do throwError "Expected54 original parameters and5 retained fields"
      let original := xs.extract 0 54
      unless (← isDefEq geoResult (mkAppN (mkConst geometry.name) original)) do
        throwError "Selected Geometry has different original parameters"
      for (x, expectedName) in (xs.extract 54 59).zip
          #[`hQuotient, `hProduct, `hOrbit, `C, `ell] do
        unless (← getFVarLocalDecl x).userName == expectedName do
          throwError "Selected retained-field order changed"
      let geo := mkAppN (mkConst selected.name) xs
      Meta.check geo
      let oldApplied := mkAppN (mkConst old.name) (original ++ #[geo])
      Meta.check oldApplied
      let oldTail ← whnf (← inferType oldApplied)
      let .forallE inputName inputType _ _ := oldTail
        | throwError "Original theorem no longer expects its Input"
      unless inputName == `Dinput && inputType.isAppOf inputInfo.name do
        throwError "Original Input binder changed"
      let inputParameters := inputType.getAppArgs
      unless inputParameters.size == inputInfo.numParams &&
          inputCtor.numParams == inputInfo.numParams do
        throwError "Original Input parameter arity changed"
      let ctorApplied := mkAppN (mkConst inputCtor.name) inputParameters
      Meta.check ctorApplied
      forallTelescope (← inferType ctorApplied) fun fields ctorResult => do
        unless fields.size == 6 do throwError "Original Input needs exactly6 fields"
        for (field, expectedName) in fields.zip
            #[`support, `isomorphism, `integerTrace, `bdShift, `BDR, `DL] do
          unless (← getFVarLocalDecl field).userName == expectedName do
            throwError "Original Input field order changed"
        unless (← isDefEq ctorResult inputType) do
          throwError "Original Input constructor result changed"
        let constructedInput := mkAppN ctorApplied fields
        Meta.check constructedInput
        let originalApplication := mkApp oldApplied constructedInput
        Meta.check originalApplication
        let tail ← inferType originalApplication
        forallTelescope tail fun tailArgs originalResult => do
          unless tailArgs.size == 2 do throwError "Original guard tail arity changed"
          for (x, expectedName) in tailArgs.zip #[`hNonSingle, `hBrauer] do
            unless (← getFVarLocalDecl x).userName == expectedName do
              throwError "Original guard tail order changed"
          unless (← isProp originalResult) do throwError "Original result is not a proposition"
        mkForallFVars (xs ++ fields) tail
    let expected ← instantiateMVars expected
    Meta.check expected
    if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
        expected.hasFVar || expected.hasLooseBVars then
      throwError "Open/placeholder expected original contract"
    let target := ``TypeALinearSelectedNoGraphMatchedR69.original_matched_of_selected_reference_inputs
    let ci ← getConstInfo target
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial original theorem"
    let .thmInfo info := ci | throwError "Expected theorem, not an axiom/definition"
    unless info.levelParams.isEmpty do throwError "Unexpected theorem universe parameters"
    for e in #[info.type, info.value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean/open stored original theorem"
    unless (← isDefEq info.type expected) do
      throwError "New theorem differs from exact parent-derived original contract"
    let expectedAfter ← instantiateMVars expected
    if expectedAfter.hasSorry || expectedAfter.hasSyntheticSorry || expectedAfter.hasMVar ||
        expectedAfter.hasFVar || expectedAfter.hasLooseBVars then
      throwError "Expected original contract became open after comparison"
    logInfo m!"FEIT_EXACT_TYPE_PASS {target}"
    logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={info.value.hasSorry} valueSynthetic={info.value.hasSyntheticSorry} valueMVar={info.value.hasMVar} valueFVar={info.value.hasFVar} valueLoose={info.value.hasLooseBVars}"
    for (label, e) in #[("TYPE", info.type), ("VALUE", info.value)] do
      let rendered := (← ppExpr e).pretty
      if rendered.length > 150000 then throwError "Selected display exceeds150000chars"
      logInfo m!"FEIT_{label} {target}: {rendered}"
      logInfo m!"FEIT_DISPLAY_LIMIT {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
    forallTelescope info.type fun xs result => do
      unless xs.size == 67 do throwError "Expected54+5+6+2 original theorem domains"
      for (x, i) in xs.toList.zipIdx do
        let decl ← getFVarLocalDecl x
        logInfo m!"FEIT_DOMAIN {i} {decl.userName}: {decl.type}"
        if decl.userName == `geo || decl.userName == `Dinput ||
            decl.userName == `Qc || decl.userName == `Tc || decl.userName == `hReduced then
          throwError "A derived Geometry/Input field has become a public premise"
        if (← isDefEq decl.type result) then
          throwError "Original result supplied directly as a public premise"
      logInfo m!"FEIT_RESULT domains={xs.size}: {result}"

feit_assert_module_axioms Feit.TypeALinearSelectedNoGraphMatchedR69

run_cmd do
  let env ← getEnv
  let some moduleIndex := env.getModuleIdx? `Feit.TypeALinearSelectedNoGraphMatchedR69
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
  let target := ``TypeALinearSelectedNoGraphMatchedR69.original_matched_of_selected_reference_inputs
  let providers := #[``TypeALinearNoGraphRawInputR46.original_matched_of_input,
    ``TypeALinearSelectedGeometryR69.selectedGeometry, ``TypeALinearNoGraphRawInputR46.Input.mk]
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
