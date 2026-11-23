import Feit.AxiomGate
import Feit.EvenSymplecticNormalizedMatchedPrefixR67

/-! Audit of the exact cached private prefix. The three exports are aliases of
internal deductions, not additional original manuscript premises or conclusions.
All private/generated declarations remain in the complete module audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

feit_assert_module_axioms Feit.EvenSymplecticNormalizedMatchedPrefixR67

run_cmd do
  let moduleName := `Feit.EvenSymplecticNormalizedMatchedPrefixR67
  let ns := `Feit.EvenSymplecticNormalizedMatchedR67
  for (suffix, publicSuffix) in #[
      (`matched_from_original_geometry, `matchedFromOriginalGeometry),
      (`original_character_witness, `originalCharacterWitness),
      (`original_point_fixed, `originalPointFixed)] do
    let target := Lean.mkPrivateNameCore moduleName (ns ++ suffix)
    let exported := ns ++ `CachedPrefix ++ publicSuffix
    let original ← getConstInfo target
    let info ← getConstInfo exported
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing direct export value {exported}"
    let .const actual levels := value.consumeMData
      | throwError "Export is not a direct constant alias {exported}"
    unless actual == target do throwError "Wrong cached private provider for {exported}"
    unless levels.length == original.levelParams.length &&
        levels.length == info.levelParams.length do
      throwError "Specialized or missing export universe parameters {exported}"
    let mut actualParameters : List Name := []
    for level in levels do
      let .param parameter := level
        | throwError "Export fixes or changes a provider universe {exported}"
      unless info.levelParams.contains parameter && !actualParameters.contains parameter do
        throwError "Export universe map is not bijective {exported}"
      actualParameters := actualParameters ++ [parameter]
    let expectedType := original.type.instantiateLevelParams original.levelParams levels
    unless info.type == expectedType do
      throwError "Export type is not the exact private type at the same universe map {exported}"
    let rec sameBinders (fuel : Nat) (left right : Expr) : CommandElabM Unit := do
      match fuel with
      | 0 => throwError "Export binder comparison exceeds512 nodes"
      | fuel+1 =>
        match left, right with
        | .forallE ln lt lb li, .forallE rn rt rb ri =>
          unless ln == rn && li == ri && lt == rt do
            throwError "Export changes original binder name/domain/implicitness {exported}"
          sameBinders fuel lb rb
        | .letE ln lt lv lb lnd, .letE rn rt rv rb rnd =>
          unless ln == rn && lt == rt && lv == rv && lnd == rnd do
            throwError "Export changes a constructed context {exported}"
          sameBinders fuel lb rb
        | .mdata _ lb, .mdata _ rb => sameBinders fuel lb rb
        | _, _ => unless left == right do throwError "Export changes the original result {exported}"
    sameBinders 512 info.type expectedType
    logInfo m!"FEIT_DIRECT_CACHE_ALIAS {exported} -> {target} levels={levels} aliasParameters={info.levelParams} originalParameters={original.levelParams}"
    logInfo m!"FEIT_CACHE_EXPORT_TYPE {exported}: {info.type}"
    logInfo m!"FEIT_CACHE_EXPORT_VALUE {exported}: {value}"
    logInfo m!"FEIT_CACHE_EXPORT_AXIOMS {exported}: {← Lean.collectAxioms exported}"
    liftTermElabM do
      let rec visit (fuel : Nat) (type : Expr) (count lets : Nat) : MetaM Unit := do
        match fuel with
        | 0 => throwError "Cached contract traversal exceeds512 nodes"
        | fuel+1 =>
          match type with
          | .forallE name domain body bi =>
            logInfo m!"FEIT_CACHE_DOMAIN {exported} {name}: {domain}"
            withLocalDecl name bi domain fun x => visit fuel (body.instantiate1 x) (count+1) lets
          | .letE name domain value body nondep =>
            logInfo m!"FEIT_CACHE_CONTEXT {exported} {name}: {domain} := {value}"
            withLetDecl name domain value (nondep := nondep) fun x =>
              visit fuel (body.instantiate1 x) count (lets+1)
          | .mdata _ body => visit fuel body count lets
          | _ =>
            logInfo m!"FEIT_CACHE_RESULT {exported}: {type}"
            logInfo m!"FEIT_CACHE_CONTRACT_COUNT {exported} domains={count} lets={lets}"
      visit 512 info.type 0 0

run_cmd do
  let moduleName := `Feit.EvenSymplecticNormalizedMatchedPrefixR67
  let ns := `Feit.EvenSymplecticNormalizedMatchedR67
  let privateName := Lean.mkPrivateNameCore moduleName
  let witnessName := privateName (ns ++ `original_character_witness)
  let normalizedName := ``Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized
  -- Only these seven exact same-witness constants occur in the failed actual inventory.
  let allowedHelpers := #[`_proof_1, `_proof_2, `_proof_3, `_proof_4,
    `_proof_5, `_proof_6, `_proof_7].map (fun suffix => witnessName ++ suffix)
  let checkNormalizedValuePath : CommandElabM Unit := do
    -- Exact raw shape observed by the separately retained head diagnostic.
    -- The first let VALUE head remains a mandatory new check, not assumed.
    let helperName := witnessName ++ `_proof_7
    let mut values : Array (Name × Expr) := #[]
    for name in #[witnessName] ++ allowedHelpers do
      let info ← getConstInfo name
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing exact normalized VALUE helper {name}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
          !info.type.hasMVar && !info.type.hasFVar &&
          !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar do
        throwError "Exact normalized VALUE helper contains a placeholder {name}"
      if name == witnessName || name == helperName then
        logInfo m!"FEIT_CACHE_PATH_TYPE {name}: {info.type}"
      logInfo m!"FEIT_CACHE_PATH_FLAGS {name} typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false"
      values := values.push (name, value)
    let getValue (name : Name) : CommandElabM Expr := do
      let some entry := values.find? (fun pair => pair.1 == name)
        | throwError "Missing exact inspected VALUE {name}"
      return entry.2
    let peel106 (initial : Expr) (used : Nat) : CommandElabM (Expr × Nat) := do
      let mut current := initial
      let mut nodes := used
      for _ in [:106] do
        if nodes >= 8192 then throwError "Exact normalized VALUE path exceeds8192 raw visits"
        nodes := nodes + 1
        match current with
        | .lam _ _ body _ => current := body
        | _ => throwError "Exact normalized VALUE path changed before106 lambdas"
      return (current, nodes)
    let peelApps (initial : Expr) (used : Nat) :
        CommandElabM (Expr × Array Expr × Nat) := do
      let mut current := initial
      let mut arguments : Array Expr := #[]
      let mut nodes := used
      let mut steps := 0
      let mut peeling := true
      while peeling do
        if steps >= 256 || nodes >= 8192 then
          throwError "Exact normalized VALUE spine exceeds256 steps or8192 raw visits"
        steps := steps + 1
        nodes := nodes + 1
        match current with
        | .app fn arg =>
          arguments := arguments.push arg
          current := fn
        | _ => peeling := false
      return (current, arguments.reverse, nodes)
    let (rootBody, nodes) ← peel106 (← getValue witnessName) 0
    let (rootHead, rootArgs, nodes) ← peelApps rootBody nodes
    unless rootHead.isConstOf ``Classical.choice && rootArgs.size == 2 do
      throwError "Exact normalized witness is not the observed Classical.choice application"
    let (helperHead, helperArgs, nodes) ← peelApps rootArgs[1]! nodes
    unless helperHead.isConstOf helperName && helperArgs.size == 106 do
      throwError "Exact witness choice proof is not SAME _proof_7 on106 arguments"
    logInfo m!"FEIT_CACHE_PATH_EDGE {witnessName} -> {helperName} choiceArgument=1 helperArguments=106"
    let (helperBody, nodes) ← peel106 (← getValue helperName) nodes
    let .letE binder _ normalizedValue residual _ := helperBody
      | throwError "Exact _proof_7 has no first let after106 lambdas"
    unless binder == `normalized do
      throwError "Exact _proof_7 first let has changed name: {binder}"
    let (bodyHead, bodyArgs, nodes) ← peelApps residual nodes
    unless bodyHead.isConstOf ``And.casesOn && bodyArgs.size == 5 do
      throwError "Exact normalized let body changed its observed And.casesOn shape"
    match bodyArgs[3]! with
    | .bvar 0 => pure ()
    | _ => throwError "Exact normalized let is not the observed immediate eliminator scrutinee"
    let (normalizedHead, normalizedArgs, nodes) ← peelApps normalizedValue nodes
    unless normalizedHead.isConstOf normalizedName do
      throwError "Exact normalized let VALUE head is not the required original provider"
    logInfo m!"FEIT_CACHE_NORMALIZED_LET_VALUE {helperName} lambdas=106 letName={binder} valueHead={normalizedName} valueArguments={normalizedArgs.size} bodyScrutineeIndex=3"
    logInfo m!"FEIT_CACHE_NORMALIZED_VALUE_PATH {#[witnessName, helperName, normalizedName]}"
    logInfo m!"FEIT_CACHE_NORMALIZED_VALUE_PATH_PASS declarations=2 checkedHelpers=8 rawNodeVisits={nodes} exactFirstLetValue=true"
  for suffix in #[`original_character_witness, `matched_from_original_geometry,
      `chosen_relation, `original_point_fixed] do
    let declaration := privateName (ns ++ suffix)
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected cached private body {declaration}"
    logInfo m!"FEIT_CACHE_PRIVATE_TYPE {declaration}: {info.type}"
    logInfo m!"FEIT_CACHE_PRIVATE_VALUE {declaration}: {value}"
  for (declaration, dependencies) in #[
      (privateName (ns ++ `original_character_witness),
        #[``Feit.EvenSymplecticNonidentityNormalizedR66.original_given_normalized]),
      (privateName (ns ++ `matched_from_original_geometry),
        #[``Feit.EvenSymplecticNormalizedNormalComparisonR66.original_normal_product_comparison,
          privateName (ns ++ `chosen_relation)]),
      (privateName (ns ++ `chosen_relation),
        #[``Feit.ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction,
          privateName (ns ++ `chosen_lower_invariant),
          privateName (ns ++ `chosen_contraction),
          privateName (ns ++ `chosen_field),
          ``Feit.CyclotomicMatchedPairData.withPrescribedNormal,
          ``Feit.G2OriginalSelectedAmbientR31.selected_action_image])] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing mandatory cached provider body {declaration}"
    for dependency in dependencies do
      if declaration == witnessName && dependency == normalizedName then
        checkNormalizedValuePath
        logInfo m!"FEIT_CACHE_REQUIRED_PROVIDER_VALUE_PATH {declaration}: {dependency}"
      else
        unless (Expr.find? (fun e => e.isConstOf dependency) value).isSome do
          throwError "Missing exact cached original/chosen provider {dependency} in {declaration}"
        logInfo m!"FEIT_CACHE_DIRECT_PROVIDER {declaration}: {dependency}"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.EvenSymplecticNormalizedMatchedPrefixR67
  let ns := `Feit.EvenSymplecticNormalizedMatchedR67
  let record := Lean.mkPrivateNameCore moduleName (ns ++ `NormalizedCharacterWitness)
  let some structureInfo := Lean.getStructureInfo? env record
    | throwError "Missing imported exact private witness structure metadata"
  let expectedFields := #[`u, `b, `beta, `originalMembership, `strictOrder, `stable,
    `lowerSelected, `betaField, `betaFixed, `signed]
  unless structureInfo.fieldNames == expectedFields do
    throwError "Cached witness fields changed"
  for field in expectedFields do
    let some (projection, _) := Lean.getProjFnInfoForField? env record field
      | throwError "Missing imported witness projection {field}"
    let info ← getConstInfo projection
    logInfo m!"FEIT_CACHE_WITNESS_PROJECTION {record}.{field} = {projection}: {info.type}"
  for instanceName in #[ns ++ `overFiniteLimits, ns ++ `groupFiniteLimits] do
    let info ← getConstInfo instanceName
    unless (info.value? (allowOpaque := true)).isSome do
      throwError "Missing imported finite-limit instance body {instanceName}"
    logInfo m!"FEIT_CACHE_INSTANCE_TYPE {instanceName}: {info.type}"
  let aliasName := ns ++ `CachedPrefix ++ `originalCharacterWitness
  unless (← getReducibilityStatus aliasName) == .semireducible do
    throwError "Witness export is not a regular semireducible def before local consumer attribute"
  logInfo m!"FEIT_CACHE_WITNESS_METADATA_PASS {record} fields={expectedFields.size}"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.EvenSymplecticNormalizedMatchedPrefixR67
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing prefix module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing prefix module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Prefix TYPE contains a placeholder/free variable {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Prefix VALUE contains a placeholder/free variable {declaration}"
      logInfo m!"FEIT_CACHE_STORED_VALUE_CHECKED {declaration} typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        logInfo m!"FEIT_CACHE_INTRINSIC_TYPE_ONLY {declaration}"
      | _ => throwError "Unexpected missing prefix stored value {declaration}"
    logInfo m!"FEIT_CACHE_INVENTORY {declaration}"
