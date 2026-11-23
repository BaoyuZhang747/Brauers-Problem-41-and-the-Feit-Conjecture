import Feit.AxiomGate
import Feit.OddDOriginalRepeatedReductionFrobeniusR67

/-! Strict audit of the original canonical-radical reduction covariance.
All ordinary TYPE/BODYs, exact original input fields, constructed SO map,
bounded raw providers and every module declaration are retained. Provider
containment alone does not prove every conclusion atom; source and actual
output review remain required, including all printed omissions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.radical_forward,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO_apply,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor_matrix,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientProduct_matrix,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.tensor_matrix_map,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_tensor_embedding_frobenius,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_kernel_frobenius,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_reduction_covariance,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Selected expression contains a placeholder {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedReductionFrobeniusR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.radical_forward
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.radical_forward
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.radical_forward
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO_apply
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO_apply
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor_matrix
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor_matrix
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientProduct_matrix
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientProduct_matrix
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientProduct_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.tensor_matrix_map
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.tensor_matrix_map
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.tensor_matrix_map
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_tensor_embedding_frobenius
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_tensor_embedding_frobenius
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_tensor_embedding_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_kernel_frobenius
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_kernel_frobenius
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_kernel_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_reduction_covariance
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_reduction_covariance
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_reduction_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius
feit_report_type Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.RadicalLanguage
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.RadicalProperties
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.PublishedRadicalLaws
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor
#print Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientProduct

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.radical_forward,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO_apply,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor_matrix,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientProduct_matrix,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.tensor_matrix_map,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_tensor_embedding_frobenius,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_kernel_frobenius,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_reduction_covariance,
    `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {← inferType hypothesis}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius
    let info ← getConstInfo target
    let required : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed, `L,
      `sigma, `FC, `A, `R, `geometry, `laws, `M, `x, `i]
    let forbidden : Array Name := #[`hfield, `hfixed, `hcomponent, `hcard, `htotal,
      `hcovariance, `hkernel_frobenius, `hembedding_frobenius, `FSO, `pc]
    forallTelescope info.type fun xs result => do
      unless xs.size == 21 do throwError "Expected21 original inputs, got{xs.size}"
      let mut inputs : Array (Name × Expr) := #[]
      for x in xs do
        let localDecl ← x.fvarId!.getDecl
        if forbidden.contains localDecl.userName then throwError "Supplied desired outcome {localDecl.userName}"
        inputs := inputs.push (localDecl.userName,x)
        logInfo m!"FEIT_STORED_INPUT_BINDER {localDecl.userName}: {localDecl.type}"
      let getInput (n : Name) : MetaM Expr := do
        let hits := inputs.filter (fun p => p.1 == n)
        unless hits.size == 1 do throwError "Expected one original input {n}"
        return hits[0]!.2
      for n in required do discard (getInput n)
      let m ← getInput `M
      let mt ← inferType m
      unless mt.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput && mt.getAppArgs.size == 15 do
        throwError "Wrong actual structural dictionary"
      for (index,name) in #[(0,`K),(3,`s),(4,`t),(5,`lengths),(6,`J),(7,`X),(8,`B),
          (9,`reduce),(10,`sigma),(11,`FC),(12,`A),(13,`R),(14,`geometry)] do
        unless mt.getAppArgs[index]! == (← getInput name) do
          throwError "Structural dictionary changed original input position {name}"
      for (structureName,fields) in #[
          (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput, #[`matrix_model, `canonical_kernel, `field_regular,
            `field_onto, `field_matrix, `fixed_factor_forms]),
          (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.PublishedRadicalLaws, #[`radical_properties, `maximal, `regular_onto_image])] do
        let some si := Lean.getStructureInfo? (← getEnv) structureName | throwError "Missing input structure"
        unless si.fieldNames == fields do throwError "Original input fields changed {structureName}"
        logInfo m!"FEIT_EXACT_INPUT_FIELDS {structureName}: {fields}"
      unless result.getAppFn'.isConstOf `Eq && result.getAppArgs.size == 3 do
        throwError "Expected literal matrix covariance equality"
      let mut pending := [result]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut fuel := 65536
      let mut count : Nat := 0
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Constructed-FSO scan exceeded65536 nodes"
          fuel := fuel - 1
          seen := seen.insert key
          if e.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO && e.getAppArgs.size == 10 then
            let args := e.getAppArgs
            for (index,name) in #[(0,`K),(5,`J),(6,`X),(7,`sigma),(8,`FC)] do
              unless args[index]! == (← getInput name) do throwError "Constructed SO map changed {name}"
            let proof := args[9]!
            if proof.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_matrix then
              unless proof.getAppArgs.back! == m do throwError "SO restriction uses another dictionary"
            else
              match proof with
              | .proj sn i body =>
                unless sn == `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput && body == m do
                  throwError "SO restriction has another matrix action"
                let some si := Lean.getStructureInfo? (← getEnv) sn | throwError "Missing dictionary metadata"
                unless si.getProjFn? i == some `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_matrix do
                  throwError "Wrong matrix-action projection"
              | _ => throwError "Expected actual dictionary matrix-action field"
            count := count + 1
            logInfo m!"FEIT_CONSTRUCTED_SO_MAP_VALUE {target}: {e}"
          match e with
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t value body _ => pending := t :: value :: body :: pending
          | .mdata _ body | .proj _ _ body => pending := body :: pending
          | _ => pure ()
      unless count == 1 do throwError "Expected one exact constructed SO map, got{count}"
      logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {result}"
      logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={xs.size}; required={required.size}; constructedSO={count}"
run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedReductionFrobeniusR67
        | throwError "Missing exact generated-helper module"
      let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
        | throwError "Missing exact generated-helper module data"
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw scan exceeded65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ =>
            if !found.contains n then found := found.push n
            if auxiliaryPrefix != .anonymous && n != auxiliaryPrefix && auxiliaryPrefix.isPrefixOf n then
              unless expandedHelpers.contains n do
                if expandedHelpers.size >= 128 then
                  throwError "Generated-helper scan exceeded128 names at {label}"
                unless moduleData.constNames.contains n do
                  throwError "Generated helper is outside exact target module: {n}"
                let helper ← getConstInfo n
                let some helperValue := helper.value? (allowOpaque := true)
                  | throwError "Missing stored generated-helper value {n}"
                unless !helper.type.hasSorry && !helper.type.hasSyntheticSorry &&
                    !helper.type.hasMVar && !helper.type.hasFVar &&
                    !helperValue.hasSorry && !helperValue.hasSyntheticSorry &&
                    !helperValue.hasMVar && !helperValue.hasFVar do
                  throwError "Generated helper contains a placeholder: {n}"
                expandedHelpers := expandedHelpers.push n
                pending := helperValue :: pending
                logInfo m!"FEIT_RAW_GENERATED_HELPER_VALUE {label}: {n}: {helperValue}"
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj n i body =>
            if #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.PublishedRadicalLaws, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput, `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput].contains n then
              let some structureInfo := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact central-cover input structure metadata {n}"
              let some projection := structureInfo.getProjFn? i
                | throwError "Missing exact central-cover input projection {n} index{i}"
              if !found.contains projection then found := found.push projection
              logInfo m!"FEIT_RAW_INPUT_PROJECTION {label}: {n} index={i} name={projection}"
            pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_GENERATED_HELPERS {label}: {expandedHelpers}"
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    let main := `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius
    let mainInfo ← getConstInfo main
    let types ← constants s!"{main}:TYPE" mainInfo.type
    for n in #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO,
        `Feit.OddDOriginalRepeatedNaturalAttachmentR67.factorMatrix, `Matrix.map] do
      unless types.contains n do throwError "Missing main TYPE provider {n}"
    logInfo m!"FEIT_REDUCTION_MAIN_TYPE_PASS {main}"
    for (target,required) in #[
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.radical_forward, #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.PublishedRadicalLaws.maximal, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.PublishedRadicalLaws.regular_onto_image, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.PublishedRadicalLaws.radical_properties]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO, #[`RingHom.map_det]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor, #[`Units.map, `RingHom.mapMatrix]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientProduct, #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.coefficientFactor]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.tensor_matrix_map, #[`Matrix.blockDiagonal'_map]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_tensor_embedding_frobenius, #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.tensor_matrix_map, `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.tensor_matrix]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_kernel_frobenius, #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.radical_forward, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.canonical_kernel, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_regular, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_onto]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_reduction_covariance, #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_kernel_frobenius, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_tensor_embedding_frobenius, `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput.section_eq]),
      (`Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius, #[`Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_reduction_covariance])
    ] do
      let info ← getConstInfo target
      let some body := info.value? (allowOpaque := true) | throwError "Missing provider body {target}"
      let found ← constants s!"{target}:VALUE" body target
      for n in required do
        unless found.contains n do throwError "Missing derived provider {n} in {target}"
      logInfo m!"FEIT_REDUCTION_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedReductionFrobeniusR67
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
