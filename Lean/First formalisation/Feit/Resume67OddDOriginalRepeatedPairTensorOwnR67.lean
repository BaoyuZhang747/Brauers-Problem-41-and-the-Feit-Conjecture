import Feit.AxiomGate
import Feit.OddDOriginalRepeatedPairTensorR67

/-! Fresh strict audit of the SAME original tensor section and one-plane
matrix family. All11 theorem bodies and12 definitions are displayed; all
module type/value expressions, including generated declarations, are checked.
Literal input/provider guards supplement source review, not replace it.
No imported body is unfolded and no Spin/component/character claim is added. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_commutes_centered,
      `Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_mem_pair,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_gram,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_matrix,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.one_plane_factor_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.one_plane_embed_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix,
      `Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_selected_matrix,
      `Feit.OddDOriginalRepeatedPairTensorR67.multiplicity_plane_exists] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedPairTensorR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_commutes_centered
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_commutes_centered
#print Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_commutes_centered
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_mem_pair
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_mem_pair
#print Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_mem_pair
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_gram
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_gram
#print Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_gram
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_det
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_det
#print Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_det
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_matrix
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_matrix
#print Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_det
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_det
#print Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_det
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.one_plane_factor_det
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.one_plane_factor_det
#print Feit.OddDOriginalRepeatedPairTensorR67.one_plane_factor_det
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.one_plane_embed_det
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.one_plane_embed_det
#print Feit.OddDOriginalRepeatedPairTensorR67.one_plane_embed_det
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix
#print Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_selected_matrix
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_selected_matrix
#print Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_selected_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPairTensorR67.multiplicity_plane_exists
feit_report_type Feit.OddDOriginalRepeatedPairTensorR67.multiplicity_plane_exists
#print Feit.OddDOriginalRepeatedPairTensorR67.multiplicity_plane_exists
#print Feit.OddDOriginalRepeatedPairTensorR67.centeredGamma
#print Feit.OddDOriginalRepeatedPairTensorR67.pairCentralizer
#print Feit.OddDOriginalRepeatedPairTensorR67.pairSO
#print Feit.OddDOriginalRepeatedPairTensorR67.hyperbolicPlane
#print Feit.OddDOriginalRepeatedPairTensorR67.planeDiagonal
#print Feit.OddDOriginalRepeatedPairTensorR67.planeRotation
#print Feit.OddDOriginalRepeatedPairTensorR67.planeRotationHom
#print Feit.OddDOriginalRepeatedPairTensorR67.planeFactor
#print Feit.OddDOriginalRepeatedPairTensorR67.planeFactorHom
#print Feit.OddDOriginalRepeatedPairTensorR67.onePlaneFactors
#print Feit.OddDOriginalRepeatedPairTensorR67.onePlaneFactorsHom
#print Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_commutes_centered,
      `Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_mem_pair,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_gram,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_rotation_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_matrix,
      `Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.one_plane_factor_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.one_plane_embed_det,
      `Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix,
      `Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_selected_matrix,
      `Feit.OddDOriginalRepeatedPairTensorR67.multiplicity_plane_exists] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix
    let info ← getConstInfo target
    let required : Array Name := #[`s, `t, `K, `lengths, `J, `X, `B, `reduce,
      `embed, `L, `a, `C, `hC, `z]
    let forbidden : Array Name := #[`hcommutes, `hcentral, `hpair, `hSO,
      `hdet, `hcomponent, `hSpin, `hLift, `hcharacter, `hfield, `hMatched,
      `hTensorMatrix, `hPlaneMatrix, `hOnePlane, `hProduct, `hOutcome]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some entry := xs.find? (fun entry => entry.1 == n)
        | throwError "Missing literal original input {n}"
      return entry.2
    let mentions (e x : Expr) : Bool := (Expr.find? (fun t => t == x) e).isSome
    let has (e : Expr) (n : Name) : Bool := (Expr.find? (fun t => t.isConstOf n) e).isSome
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) : MetaM Nat := do
      match fuel with
      | 0 => throwError "Original one-plane telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied derived outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_PAIR_INPUT {n}: {t}"
            return (← visit fuel (body.instantiate1 x) (xs.push (n,x))) + 1
        | .letE .. => throwError "Unexpected outer let in original one-plane theorem"
        | .mdata _ body => visit fuel body xs
        | _ =>
          for n in required do
            unless (xs.filter (fun pair => pair.1 == n)).size == 1 do
              throwError "Expected exactly one SAME original input {n}"
          let lengths ← get xs `lengths
          let J ← get xs `J
          let X ← get xs `X
          let B ← get xs `B
          let reduce ← get xs `reduce
          let embed ← get xs `embed
          let L ← get xs `L
          let a ← get xs `a
          let C ← get xs `C
          let hC ← get xs `hC
          let z ← get xs `z
          let expectedInput ← mkAppM
            ``Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput
            #[lengths,J,X,B,reduce,embed]
          unless ← isDefEq (← inferType L) expectedInput do
            throwError "L is not the SAME literal natural tensor input"
          let gramType ← inferType hC
          unless gramType.getAppFn.isConstOf ``Eq && mentions gramType B &&
              mentions gramType a && mentions gramType C &&
              has gramType ``Matrix.transpose &&
              has gramType ``Feit.OddDOriginalRepeatedPairTensorR67.hyperbolicPlane do
            throwError "hC is not the actual selected-factor Gram chart"
          unless e.getAppFn.isConstOf ``Eq && e.getAppArgs.size == 3 do
            throwError "Expected one literal tensor matrix equality"
          let left := e.getAppArgs[1]!
          let right := e.getAppArgs[2]!
          let pairHom ← mkAppM ``Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom
            #[lengths,J,X,B,reduce,embed,L,a,C,hC]
          let actualPair ← mkAppM ``DFunLike.coe #[pairHom,z]
          let actualFactors ← mkAppM ``Feit.OddDOriginalRepeatedPairTensorR67.onePlaneFactors
            #[B,a,C,hC,z]
          unless mentions left actualPair do
            throwError "Matrix left side is not the SAME actual onePlanePairHom value"
          unless has right ``Matrix.blockDiagonal' && mentions right lengths &&
              mentions right actualFactors do
            throwError "Matrix right side is not the SAME actual ordered block tensor family"
          logInfo m!"FEIT_STORED_PAIR_INPUT_L {expectedInput}"
          logInfo m!"FEIT_STORED_PAIR_GRAM {gramType}"
          logInfo m!"FEIT_STORED_PAIR_CONCLUSION {e}"
          return 0
    let count ← visit 128 info.type #[]
    unless count == 15 do
      throwError "Expected15 actual one-plane binders, got{count}"
    logInfo m!"FEIT_STORED_PAIR_INPUT_PASS {target}: forall={count}; required={required.size}; outerLets=0"

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw scan exceeded65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ => if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj n i body =>
            if n == `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput then
              let some structureInfo := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact tensor input structure metadata {n}"
              let some projection := structureInfo.getProjFn? i
                | throwError "Missing exact tensor input projection {n} index{i}"
              if !found.contains projection then found := found.push projection
              logInfo m!"FEIT_RAW_INPUT_PROJECTION {label}: {n} index={i} name={projection}"
            pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    -- Only these five exact generated theorem names were observed in the failed
    -- own inventory. Inspect one only when a raw VALUE edge reaches it.
    let generatedProofProviders (target : Name) (rootNames required : Array Name) :
        MetaM (Array Name) := do
      unless target == `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom do
        throwError "Generated proof traversal requested for an unapproved root {target}"
      let allowed : Array Name := #[
        `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom._proof_1,
        `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom._proof_2,
        `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom._proof_3,
        `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom._proof_4,
        `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom._proof_5]
      let env ← getEnv
      let moduleName := `Feit.OddDOriginalRepeatedPairTensorR67
      let some moduleIndex := env.getModuleIdx? moduleName
        | throwError "Missing generated-proof owner module {moduleName}"
      let some moduleData := env.header.moduleData[moduleIndex.toNat]?
        | throwError "Missing generated-proof owner inventory {moduleName}"
      for n in allowed do
        unless moduleData.constNames.contains n do
          throwError "Observed generated proof no longer belongs to the SAME module: {n}"
      let mut pending : Array (Name × Array Name) := #[]
      let mut queued : Array Name := #[]
      for n in allowed do
        if rootNames.contains n then
          pending := pending.push (n, #[target, n])
          queued := queued.push n
      let mut cursor : Nat := 0
      let mut visited : Array Name := #[]
      let mut found : Array Name := #[]
      while cursor < pending.size do
        let (n, path) := pending[cursor]!
        cursor := cursor + 1
        if visited.contains n then
          throwError "Duplicate generated-proof work item {n}"
        unless allowed.contains n && moduleData.constNames.contains n do
          throwError "Generated-proof traversal escaped its exact owned allowlist: {n}"
        if visited.size >= 5 || path.size > 6 then
          throwError "Generated-proof traversal exceeded five owned nodes/depth five"
        visited := visited.push n
        let info ← getConstInfo n
        match info with
        | .thmInfo _ => pure ()
        | _ => throwError "Expected an actual generated theorem {n}"
        let some value := info.value? (allowOpaque := true)
          | throwError "Missing mandatory generated theorem value {n}"
        unless ← isProp info.type do
          throwError "Generated theorem TYPE is not Prop {n}"
        unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
            !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
            !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
          throwError "Generated theorem TYPE/VALUE contains a placeholder {n}"
        logInfo m!"FEIT_OWNED_PROOF_FLAGS {n}: kind=theorem prop=true typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
        withOptions (fun options => options.setBool `pp.proofs true) do
          logInfo m!"FEIT_OWNED_PROOF_TYPE {n}: {info.type}"
          logInfo m!"FEIT_OWNED_PROOF_VALUE {n}: {value}"
        let types ← constants s!"{n}:TYPE" info.type
        let values ← constants s!"{n}:VALUE" value
        if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
          throwError "Unexpected supplied original component outcome in generated proof {n}"
        logInfo m!"FEIT_OWNED_PROOF_REACHABLE {n}: path={path}"
        for provider in required do
          if values.contains provider && !found.contains provider then
            found := found.push provider
            logInfo m!"FEIT_OWNED_PROOF_PROVIDER_PATH {provider}: path={path.push provider}"
        for next in allowed do
          if values.contains next && !queued.contains next then
            queued := queued.push next
            pending := pending.push (next, path.push next)
      for provider in required do
        unless found.contains provider do
          throwError "Missing SAME-parent owned generated-proof path to provider {provider}"
      logInfo m!"FEIT_OWNED_PROOF_GRAPH_PASS {target}: visited={visited}; providers={found}; maxNodes=5; maxDepth=5; maxRawDistinctNodes=655360"
      return found
    for (target, requiredType, requiredValue) in #[
      (`Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix,
        #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput,
          `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom,
          `Feit.OddDOriginalRepeatedPairTensorR67.onePlaneFactors,
          `Matrix.blockDiagonal'],
        #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.tensor_matrix]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_commutes_centered,
        #[`Feit.OddDOriginalRepeatedPairTensorR67.centeredGamma,
          `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput],
        #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.tensor_matrix]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_mem_pair,
        #[`Feit.OddDOriginalRepeatedPairTensorR67.pairCentralizer],
        #[`Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_commutes_centered]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.one_plane_embed_det,
        #[`Feit.OddDOriginalRepeatedPairTensorR67.onePlaneFactors],
        #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.natural_determinant_tensor,
          `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.section_eq,
          `Feit.OddDOriginalRepeatedPairTensorR67.one_plane_factor_det]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom,
        #[`Feit.OddDOriginalRepeatedPairTensorR67.pairSO],
        #[`Feit.OddDOriginalRepeatedPairTensorR67.one_plane_embed_det,
          `Feit.OddDOriginalRepeatedPairTensorR67.tensor_section_mem_pair]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_selected_matrix,
        #[`Feit.OddDOriginalRepeatedPairTensorR67.onePlaneFactors,
          `Feit.OddDOriginalRepeatedPairTensorR67.planeDiagonal],
        #[`Feit.OddDOriginalRepeatedPairTensorR67.plane_factor_matrix]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.centeredGamma,
        #[], #[`Matrix.diagonal, `Feit.CenteredJordanStringsR2.weight]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.pairSO,
        #[], #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.naturalSO,
          `Feit.OddDOriginalRepeatedPairTensorR67.pairCentralizer]),
      (`Feit.OddDOriginalRepeatedPairTensorR67.onePlaneFactors,
        #[], #[`Function.update, `Feit.OddDOriginalRepeatedPairTensorR67.planeFactor])
    ] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing mandatory pair tensor body {target}"
      let types ← constants s!"{target}:TYPE" info.type
      let values ← constants s!"{target}:VALUE" value
      for n in requiredType do
        unless types.contains n do throwError "Missing literal original input {n} in{target}"
      if target == `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom then
        let generated ← generatedProofProviders target values requiredValue
        for n in requiredValue do
          unless generated.contains n do
            throwError "Missing checked owned generated tensor/plane provider {n} in{target}"
      else
        for n in requiredValue do
          unless values.contains n do throwError "Missing actual tensor/plane provider {n} in{target}"
      if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
        throwError "Unexpected supplied original component outcome in{target}"
      logInfo m!"FEIT_PAIR_TENSOR_PROVIDER_PASS {target}: type={requiredType}; value={requiredValue}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedPairTensorR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    else
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Missing mandatory stored value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
