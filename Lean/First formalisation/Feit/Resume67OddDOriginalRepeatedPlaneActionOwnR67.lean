import Feit.AxiomGate
import Feit.OddDOriginalRepeatedPlaneActionR67

/-! Fresh strict audit of the SAME selected tensor plane and its matrix action.
All seven selected theorem TYPE/VALUE expressions, all five declared data
definitions and the exact frame constructor/fields are displayed. Every target
module declaration is inventoried and checked without namespace filtering.
The main audit compares literal input types and the exact matrix conclusion;
raw provider checks remain occurrence checks supported by source/output review.
No imported body is unfolded, no complement basis is postulated, and no Spin,
component, Frobenius-rationality or character conclusion is inferred here. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedPlaneActionR67.block_diagonal_mulVec,
      `Feit.OddDOriginalRepeatedPlaneActionR67.one_kronecker_mul_column,
      `Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_selected,
      `Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_other,
      `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_column_action,
      `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_outside_action,
      `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedPlaneActionR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPlaneActionR67.block_diagonal_mulVec
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.block_diagonal_mulVec
#print Feit.OddDOriginalRepeatedPlaneActionR67.block_diagonal_mulVec
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPlaneActionR67.one_kronecker_mul_column
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.one_kronecker_mul_column
#print Feit.OddDOriginalRepeatedPlaneActionR67.one_kronecker_mul_column
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_selected
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_selected
#print Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_selected
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_other
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_other
#print Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_other
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_column_action
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_column_action
#print Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_column_action
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_outside_action
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_outside_action
#print Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_outside_action
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns
#print Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns
#print Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude
#print Feit.OddDOriginalRepeatedPlaneActionR67.blockIncludeLinear
#print Feit.OddDOriginalRepeatedPlaneActionR67.tensorColumn
#print Feit.OddDOriginalRepeatedPlaneActionR67.planeWeight
#print Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.mk
#print Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.mk
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis
#print Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.positive
#print Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.positive
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.negative
#print Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.negative
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis_positive
#print Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis_positive
feit_report_type Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis_negative
#print Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis_negative

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedPlaneActionR67.block_diagonal_mulVec,
      `Feit.OddDOriginalRepeatedPlaneActionR67.one_kronecker_mul_column,
      `Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_selected,
      `Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude_other,
      `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_column_action,
      `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_outside_action,
      `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns] do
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
    let target := `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns
    let info ← getConstInfo target
    let required : Array Name := #[`s, `t, `K, `lengths, `J, `X, `B, `reduce,
      `embed, `L, `a, `C, `hC, `frame, `z, `M, `hplus, `hminus, `houtside]
    let forbidden : Array Name := #[`hPlaneMatrix, `hMatrixEq, `hOnePlane,
      `hcomponent, `hSpin, `hLift, `hcharacter, `hfield, `hMatched, `hOutcome,
      `hActor, `hFull, `hProduct, `hFinal]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some entry := xs.find? (fun entry => entry.1 == n)
        | throwError "Missing literal plane input {n}"
      return entry.2
    let mentions (e x : Expr) : Bool := (Expr.find? (fun t => t == x) e).isSome
    let has (e : Expr) (n : Name) : Bool := (Expr.find? (fun t => t.isConstOf n) e).isSome
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) : MetaM Nat := do
      match fuel with
      | 0 => throwError "Original plane telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied derived outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_PLANE_INPUT {n}: {t}"
            return (← visit fuel (body.instantiate1 x) (xs.push (n,x))) + 1
        | .letE .. => throwError "Unexpected outer let in original plane theorem"
        | .mdata _ body => visit fuel body xs
        | _ =>
          for n in required do
            unless (xs.filter (fun pair => pair.1 == n)).size == 1 do
              throwError "Expected exactly one SAME plane input {n}"
          let s ← get xs `s
          let K ← get xs `K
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
          let frame ← get xs `frame
          let z ← get xs `z
          let M ← get xs `M
          let hplus ← get xs `hplus
          let hminus ← get xs `hminus
          let houtside ← get xs `houtside
          let expectedInput ← mkAppM
            ``Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput
            #[lengths,J,X,B,reduce,embed]
          unless ← isDefEq (← inferType L) expectedInput do
            throwError "L is not the SAME literal natural tensor input"
          let expectedFrame ← mkAppM
            ``Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame #[lengths,a,C]
          unless ← isDefEq (← inferType frame) expectedFrame do
            throwError "frame is not the SAME selected tensor frame"
          let tensorIndex ← mkAppM
            ``Feit.OddDOriginalRepeatedNaturalAttachmentR67.TensorIndex #[lengths]
          let vectorType ← mkArrow tensorIndex K
          unless ← isDefEq (← inferType M) (← mkArrow tensorIndex vectorType) do
            throwError "M is not the literal tensor-index matrix over SAME K"
          let gramType ← inferType hC
          unless gramType.getAppFn.isConstOf ``Eq && mentions gramType B &&
              mentions gramType a && mentions gramType C && has gramType ``Sum.inr &&
              has gramType ``Matrix.transpose &&
              has gramType ``Feit.OddDOriginalRepeatedPairTensorR67.hyperbolicPlane do
            throwError "hC is not the actual selected-factor Gram chart"
          let twoS ← mkAppM ``Nat.mul #[mkNatLit 2,s]
          let finS ← mkAppM ``Fin #[twoS]
          let selectedBlock ← mkAppOptM ``Sum.inr #[some finS, some (← inferType a), some a]
          let d := mkApp lengths selectedBlock
          let finD ← mkAppM ``Fin #[d]
          let finTwo ← mkAppM ``Fin #[mkNatLit 2]
          let pairIndex ← mkAppM ``Prod #[finD,finTwo]
          let sumIndex ← mkAppM ``Sum #[finD,finD]
          let localVectorType ← mkArrow pairIndex K
          let basis ← mkAppM ``Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis #[frame]
          let basisType ← inferType basis
          let basisArgs := basisType.getAppArgs
          unless basisType.getAppFn.isConstOf ``Module.Basis && basisArgs.size >= 3 do
            throwError "Selected frame is not an actual Module.Basis"
          unless (← isDefEq basisArgs[0]! sumIndex) &&
              (← isDefEq basisArgs[1]! K) && (← isDefEq basisArgs[2]! localVectorType) do
            throwError "Selected frame basis has the wrong literal index or vector space"
          let positive ← mkAppM ``Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.positive #[frame]
          let negative ← mkAppM ``Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.negative #[frame]
          let zeroFin ← mkAppOptM ``OfNat.ofNat #[some finTwo, some (mkNatLit 0), none]
          let oneFin ← mkAppOptM ``OfNat.ofNat #[some finTwo, some (mkNatLit 1), none]
          let zValue ← mkAppM ``Units.val #[z]
          let zInverse ← mkAppM ``Inv.inv #[z]
          let zInverseValue ← mkAppM ``Units.val #[zInverse]
          for (label, h, vectors, k, weight) in #[
              ("positive",hplus,positive,zeroFin,zValue),
              ("negative",hminus,negative,oneFin,zInverseValue)] do
            forallTelescope (← inferType h) fun js result => do
              unless js.size == 1 && (← isDefEq (← inferType js[0]!) finD) do
                throwError "Wrong literal {label} column index"
              let column ← mkAppM ``Feit.OddDOriginalRepeatedPlaneActionR67.tensorColumn
                #[lengths,a,C,mkApp vectors js[0]!,k]
              let left ← mkAppM ``Matrix.mulVec #[M,column]
              let right ← mkAppM ``SMul.smul #[weight,column]
              unless ← isDefEq result (← mkEq left right) do
                throwError "{label} law does not use SAME M/frame/C/z and tensor column"
              logInfo m!"FEIT_LITERAL_PLANE_COLUMN {label}: {result}"
          forallTelescope (← inferType houtside) fun args result => do
            unless args.size == 2 && (← isDefEq (← inferType args[0]!) vectorType) do
              throwError "Outside law has wrong vector domain or extra assumption"
            let v := args[0]!
            forallTelescope (← inferType args[1]!) fun ps zeroResult => do
              unless ps.size == 1 && (← isDefEq (← inferType ps[0]!) pairIndex) do
                throwError "Outside law vanishes on the wrong selected block"
              unless zeroResult.getAppFn.isConstOf ``Eq && zeroResult.getAppArgs.size == 3 do
                throwError "Outside selected-block condition is not an equality"
              let zeroArgs := zeroResult.getAppArgs
              let left := zeroArgs[1]!
              unless left.isApp && left.appFn! == v do
                throwError "Outside condition is not evaluation of SAME vector"
              let index := left.appArg!
              let indexArgs := index.getAppArgs
              unless index.getAppFn.isConstOf ``Sigma.mk && indexArgs.size == 4 &&
                  (← isDefEq indexArgs[2]! selectedBlock) && (← isDefEq indexArgs[3]! ps[0]!) do
                throwError "Outside condition does not use literal selected Sum.inr block"
              let zeroK ← mkAppOptM ``OfNat.ofNat #[some K, some (mkNatLit 0), none]
              unless ← isDefEq zeroArgs[2]! zeroK do
                throwError "Outside condition is not literal vanishing"
            let action ← mkAppM ``Matrix.mulVec #[M,v]
            unless ← isDefEq result (← mkEq action v) do
              throwError "Outside conclusion is not SAME M fixing SAME v"
            logInfo m!"FEIT_LITERAL_PLANE_OUTSIDE {result}"
          let pairHom ← mkAppM ``Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom
            #[lengths,J,X,B,reduce,embed,L,a,C,hC]
          let actualPair ← mkAppM ``DFunLike.coe #[pairHom,z]
          let actualCentralizer ← mkAppM ``Subtype.val #[actualPair]
          let actualUnit ← mkAppM ``Subtype.val #[actualCentralizer]
          let actualMatrix ← mkAppM ``Units.val #[actualUnit]
          unless ← isDefEq e (← mkEq M actualMatrix) do
            throwError "Conclusion is not M equal to SAME onePlanePairHom underlying matrix"
          logInfo m!"FEIT_STORED_PLANE_INPUT_L {expectedInput}"
          logInfo m!"FEIT_STORED_PLANE_FRAME {expectedFrame}"
          logInfo m!"FEIT_STORED_PLANE_BASIS {basisType}"
          logInfo m!"FEIT_STORED_PLANE_GRAM {gramType}"
          logInfo m!"FEIT_STORED_PLANE_CONCLUSION {e}"
          return 0
    let count ← visit 128 info.type #[]
    unless count == 20 do
      throwError "Expected20 actual plane binders, got{count}"
    logInfo m!"FEIT_STORED_PLANE_INPUT_PASS {target}: forall={count}; required={required.size}; outerLets=0"

run_cmd do
  let structureName := `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame
  let some frameInfo := Lean.getStructureInfo? (← getEnv) structureName
    | throwError "Missing actual SelectedTensorFrame metadata"
  let fields := #[`basis, `positive, `negative, `basis_positive, `basis_negative]
  unless frameInfo.fieldNames.size == fields.size do
    throwError "Unexpected SelectedTensorFrame field inventory"
  for i in [:fields.size] do
    let some field := frameInfo.getProjFn? i
      | throwError "Missing SelectedTensorFrame field index{i}"
    unless field == structureName ++ fields[i]! do
      throwError "Unexpected SelectedTensorFrame field {field}"
    let info ← getConstInfo field
    logInfo m!"FEIT_SELECTED_FRAME_FIELD {field}: {info.type}"
  logInfo m!"FEIT_SELECTED_FRAME_FIELD_PASS {structureName}: five literal fields"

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
            if n == `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput ||
                n == `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame ||
                n == `Units then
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
    for (target, requiredType, requiredValue) in #[
      (`Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns,
        #[`Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput,
          `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame,
          `Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom,
          `Feit.OddDOriginalRepeatedPlaneActionR67.tensorColumn],
        #[`Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_column_action,
          `Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_outside_action,
          `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis,
          `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis_positive,
          `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.basis_negative]),
      (`Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_column_action,
        #[`Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom,
          `Feit.OddDOriginalRepeatedPlaneActionR67.tensorColumn,
          `Feit.OddDOriginalRepeatedPlaneActionR67.planeWeight],
        #[`Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix,
          `Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_selected_matrix,
          `Feit.OddDOriginalRepeatedPlaneActionR67.block_diagonal_mulVec,
          `Feit.OddDOriginalRepeatedPlaneActionR67.one_kronecker_mul_column]),
      (`Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_outside_action,
        #[`Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom],
        #[`Feit.OddDOriginalRepeatedPairTensorR67.original_one_plane_pair_matrix,
          `Feit.OddDOriginalRepeatedPlaneActionR67.block_diagonal_mulVec]),
      (`Feit.OddDOriginalRepeatedPlaneActionR67.tensorColumn,
        #[], #[`Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude, `Units.val]),
      (`Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude,
        #[], #[`Function.update, `Sum.inr]),
      (`Feit.OddDOriginalRepeatedPlaneActionR67.blockIncludeLinear,
        #[], #[`Feit.OddDOriginalRepeatedPlaneActionR67.blockInclude]),
      (`Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.mk,
        #[`Module.Basis], #[])
    ] do
      let info ← getConstInfo target
      let types ← constants s!"{target}:TYPE" info.type
      for n in requiredType do
        unless types.contains n do throwError "Missing literal plane input {n} in{target}"
      if let some value := info.value? (allowOpaque := true) then
        let values ← constants s!"{target}:VALUE" value
        for n in requiredValue do
          unless values.contains n do throwError "Missing actual plane provider {n} in{target}"
      else
        unless target == `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.mk &&
            requiredValue.isEmpty do
          throwError "Missing mandatory plane body {target}"
      if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
        throwError "Unexpected supplied original component outcome in{target}"
      logInfo m!"FEIT_PLANE_PROVIDER_PASS {target}: type={requiredType}; value={requiredValue}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedPlaneActionR67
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
