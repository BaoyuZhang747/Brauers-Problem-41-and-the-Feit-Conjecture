import Feit.AxiomGate
import Feit.OddDOriginalRepeatedQuotientFrobeniusR67

/-! Exact original quotient Frobenius audit. Both square maps are constructed;
primitive Spin/natural coefficient and terminal equivariance remain explicit.
All selected TYPE/BODYs and every stored declaration are checked. Raw-provider
containment does not replace independent source and actual-output review. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.spin_frobenius_center,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.antidiagonal_frobenius_stable,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_representative,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_projection,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_spin,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_regular_frobenius_square,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Selected expression contains a placeholder {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedQuotientFrobeniusR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.spin_frobenius_center
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.spin_frobenius_center
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.spin_frobenius_center
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.antidiagonal_frobenius_stable
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.antidiagonal_frobenius_stable
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.antidiagonal_frobenius_stable
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_representative
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_representative
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_representative
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_projection
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_projection
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_projection
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_spin
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_spin
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_spin
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_regular_frobenius_square
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_regular_frobenius_square
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_regular_frobenius_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares
feit_report_type Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.centerFrobenius
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.fixedCentralizerMap
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius
#print Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointCentralizerFrobenius

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.spin_frobenius_center,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.antidiagonal_frobenius_stable,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_representative,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_projection,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_spin,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_regular_frobenius_square,
    `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {← inferType hypothesis}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares
    let info ← getConstInfo target
    let required : Array Name := #[`K, `Spin, `s, `t, `lengths, `J, `X, `B, `reduce,
      `embed, `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `spinGeometry,
      `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `S, `alpha, `beta,
      `eAdj, `hAdj, `sigma, `FC, `U, `ambientGeometry, `M, `FS, `hFS, `huSpin,
      `hpi, `FT, `hterminal]
    let forbidden : Array Name := #[`FAdj, `FReg, `FSO, `hSO, `hReg, `hfield,
      `hcomponent, `hcard, `htotal, `pc, `hdiagonal_fixed]
    forallTelescope info.type fun xs result => do
      unless xs.size == 44 do throwError "Expected44 original inputs, got{xs.size}"
      let mut inputs : Array (Name × Expr) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if forbidden.contains d.userName then throwError "Supplied final outcome {d.userName}"
        inputs := inputs.push (d.userName,x)
        logInfo m!"FEIT_STORED_INPUT_BINDER {d.userName}: {d.type}"
      let getInput (n : Name) : MetaM Expr := do
        let hits := inputs.filter (fun p => p.1 == n)
        unless hits.size == 1 do throwError "Expected one original input {n}"
        return hits[0]!.2
      for n in required do discard (getInput n)
      let exactNamed (e : Expr) (head : Name) (names : Array Name) : MetaM Unit := do
        unless e.getAppFn'.isConstOf head do throwError "Wrong constructed map head {head}: {e}"
        let args := e.getAppArgs
        let ci ← getConstInfo head
        forallTelescope ci.type fun ys _ => do
          unless args.size == ys.size do throwError "Wrong full application arity {head}"
          let mut matched : Array Name := #[]
          for i in [:ys.size] do
            let d ← ys[i]!.fvarId!.getDecl
            let originalName := if head == `Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap && d.userName == `soGeometry then `ambientSOGeometry else d.userName
            if names.contains originalName then
              unless args[i]! == (← getInput originalName) do
                throwError "Constructed map changed argument position {head}.{d.userName}/{originalName}"
              matched := matched.push originalName
          for n in names do
            unless (matched.filter (· == n)).size == 1 do throwError "Missing positional map input {head}.{n}"
        logInfo m!"FEIT_QUOTIENT_CONSTRUCTED_MAP {head}: {e}"
      let homApp (e : Expr) : MetaM (Expr × Expr) := do
        let args := e.getAppArgs
        unless e.getAppFn'.isConstOf `DFunLike.coe && args.size >= 2 do
          throwError "Expected literal bundled hom application: {e}"
        return (args[args.size-2]!,args[args.size-1]!)
      let m ← getInput `M
      let mt ← inferType m
      unless mt.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput && mt.getAppArgs.size == 15 do
        throwError "Wrong canonical dictionary type"
      for (i,n) in #[(0,`K),(3,`s),(4,`t),(5,`lengths),(6,`J),(7,`X),(8,`B),(9,`reduce),(10,`sigma),(11,`FC),(12,`A),(13,`U),(14,`ambientGeometry)] do
        unless mt.getAppArgs[i]! == (← getInput n) do throwError "Dictionary changed original position {n}"
      logInfo m!"FEIT_QUOTIENT_DICTIONARY {target}: {mt}"
      for n in #[`hpi, `hterminal] do
        let ty ← inferType (← getInput n)
        unless ty.isForall do throwError "Primitive square must quantify actual points {n}"
        logInfo m!"FEIT_QUOTIENT_PRIMITIVE_SQUARE {n}: {ty}"
      unless result.getAppFn'.isConstOf `And && result.getAppArgs.size == 2 do
        throwError "Expected two deduced quotient squares"
      let mut adjointMaps : Array Expr := #[]
      for k in [:2] do
        let actualAdjMap ← forallTelescope result.getAppArgs[k]! fun ys equality => do
          unless ys.size == 1 && equality.getAppFn'.isConstOf `Eq && equality.getAppArgs.size == 3 do
            throwError "Expected one-point quantified equality in square{k}"
          let ea := equality.getAppArgs
          let (fAdj,leftPoint) ← homApp ea[1]!
          let (leftQ,x) ← homApp leftPoint
          let (rightQ,rightPoint) ← homApp ea[2]!
          let (fSource,y) ← homApp rightPoint
          unless leftQ == rightQ && x == ys[0]! && y == ys[0]! do
            throwError "Square changed quotient map or original point"
          exactNamed fAdj `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointCentralizerFrobenius
            #[`Spin, `eAdj, `FS, `hFS, `uSpin, `huSpin]
          if k == 0 then
            unless leftQ.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap do
              throwError "Wrong natural quotient map"
            exactNamed leftQ `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap #[`K, `J, `X, `h2, `uSO, `hu, `hX]
            exactNamed fSource `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO #[`K, `J, `X, `sigma, `FC]
            let proof := fSource.getAppArgs.back!
            if proof.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_matrix then
              unless proof.getAppArgs.back! == m do throwError "Another matrix-action dictionary"
            else
              match proof with
              | .proj sn i body =>
                unless sn == `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput && body == m do
                  throwError "Wrong matrix-action projection"
                let some si := Lean.getStructureInfo? (← getEnv) sn | throwError "Missing dictionary metadata"
                unless si.getProjFn? i == some `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_matrix do
                  throwError "Wrong exact matrix-action field"
              | _ => throwError "Expected actual matrix-action field"
          else
            exactNamed leftQ `Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap
              #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed, `L, `bits, `D, `h2, `hodd, `uSO, `A, `P, `Spin, `spinGeometry, `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `S, `alpha, `beta, `eAdj, `hAdj]
            exactNamed fSource `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius
              #[`K, `Spin, `alpha, `beta, `FS, `hFS, `FT, `hterminal, `uSpin, `huSpin]
          logInfo m!"FEIT_QUOTIENT_SQUARE {k}: {equality}"
          return fAdj
        adjointMaps := adjointMaps.push actualAdjMap
      unless adjointMaps.size == 2 && adjointMaps[0]! == adjointMaps[1]! do
        throwError "The two squares use different adjoint Frobenius maps"
      logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {result}"
      logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={xs.size}; required={required.size}; squares=2"

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedQuotientFrobeniusR67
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
            if #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput].contains n then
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
    let main := `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares
    let mainInfo ← getConstInfo main
    let types ← constants s!"{main}:TYPE" mainInfo.type
    for n in #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointCentralizerFrobenius, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius,
        `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO,
        `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap,
        `Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap,
        `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput,
        `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput] do
      unless types.contains n do throwError "Missing main TYPE provider {n}"
    logInfo m!"FEIT_QUOTIENT_MAIN_TYPE_PASS {main}"
    for (target,required) in #[
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.centerFrobenius, #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.spin_frobenius_center]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius, #[`QuotientGroup.map]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius, #[`QuotientGroup.map, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.antidiagonal_frobenius_stable]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_projection, #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_representative, `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_representative, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius, #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.fixedCentralizerMap, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_spin]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointCentralizerFrobenius, #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.fixedCentralizerMap, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection, #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularFrobenius_projection]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square, #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.spin_to_SO_onto, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointFrobenius_representative, `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_matrix]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_regular_frobenius_square, #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection]),
      (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_quotient_frobenius_squares, #[`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square, `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection])
    ] do
      let info ← getConstInfo target
      let some body := info.value? (allowOpaque := true) | throwError "Missing provider body {target}"
      let found ← constants s!"{target}:VALUE" body target
      for n in required do
        unless found.contains n do throwError "Missing derived provider {n} in {target}"
      logInfo m!"FEIT_QUOTIENT_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedQuotientFrobeniusR67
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
