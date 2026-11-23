import Feit.AxiomGate
import Feit.OddDOriginalCanonicalMatrixGeneratorsR67

/-! Exact original D/J matrix-correction audit. Source/output review retains
the original Spin attachments. Occurrence guards are labelled as occurrence
guards; the theta, prime coefficient, scalar power and correction order have
separate exact-expression checks. All generated stored declarations are audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

feit_assert_module_axioms Feit.OddDOriginalCanonicalMatrixGeneratorsR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCoefficient_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCorrection_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCorrection_gram
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeAction_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeAction_trace
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeAction_primeTrace
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeAction_theta
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection_gram
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection_det
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphAction_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphAction_trace
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphAction_primeTrace
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphAction_theta

private def lookupOriginal (xs : Array Expr) (name : Name) : MetaM Expr := do
  for x in xs do
    if (← getFVarLocalDecl x).userName == name then return x
  throwError "Missing exact original local {name}"

/-- Apply every raw declaration binder by its original name, synthesizing all
instance slots, including trailing ones. Do not unfold the terminal result. -/
private def applyOriginal (name : Name) (xs : Array Expr) : MetaM Expr := do
  let e ← mkConstWithFreshMVarLevels name
  let rec visit (fuel : Nat) (e type : Expr) : MetaM Expr := do
    match fuel with
    | 0 => throwError "Original application exceeded96 raw binders: {name}"
    | fuel+1 =>
      match type with
      | .forallE binder domain body bi =>
        let x ← if bi.isInstImplicit then synthInstance domain else lookupOriginal xs binder
        unless ← isDefEq (← inferType x) domain do
          throwError "Wrong original domain {name}.{binder}"
        visit fuel (mkApp e x) (body.instantiate1 x)
      | .mdata _ body => visit fuel e body
      | _ => return e
  visit 96 e (← inferType e)

private def hasConstant (e : Expr) (n : Name) : Bool :=
  (Expr.find? (fun t => t.isConstOf n) e).isSome

run_cmd do
  let ns := `Feit.OddDOriginalCanonicalMatrixGeneratorsR67
  let selected := #[`primeCoefficient, `primeCoefficient_apply, `primeScalars,
    `primeCorrection, `primeCorrection_val, `primeCorrection_gram,
    `primeAction, `primeAction_val, `primeAction_trace, `primeAction_primeTrace,
    `primeAction_theta, `signScalars, `graphCorrection, `graphCorrection_val,
    `graphCorrection_gram, `graphCorrection_det, `graphAction, `graphAction_val,
    `graphAction_trace, `graphAction_primeTrace, `graphAction_theta]
  for suffix in selected do
    let name := ns ++ suffix
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected stored matrix correction {name}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
        !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Selected matrix correction contains placeholder/free variable {name}"
    logInfo m!"FEIT_MATRIX_SELECTED_FLAGS {name} typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false"
    logInfo m!"FEIT_MATRIX_SELECTED_TYPE {name}: {info.type}"
    logInfo m!"FEIT_MATRIX_SELECTED_VALUE {name}: {value}"
    logInfo m!"FEIT_MATRIX_SELECTED_AXIOMS {name}: {← Lean.collectAxioms name}"
    if info.isTheorem then
      liftTermElabM do
        forallTelescope info.type fun xs result => do
          let allowed := #[`S, `F, `lengths, `p, `hp, `a, `ha, `hodd, `htwo, `psi, `s0, `u, `x]
          for x in xs do
            let ld ← getFVarLocalDecl x
            unless ld.binderInfo.isInstImplicit || allowed.contains ld.userName do
              throwError "Unexpected public input {name}.{ld.userName}"
            unless ld.binderInfo.isInstImplicit do
              if ← isProp ld.type then
                unless #[`hp, `ha, `hodd, `htwo].contains ld.userName do
                  throwError "Unexpected public proposition premise {name}.{ld.userName}"
            logInfo m!"FEIT_MATRIX_DOMAIN {name} {ld.userName}: {ld.type}"
          unless result.isAppOfArity ``Eq 3 do throwError "Matrix result is not an equality {name}"
          let args := result.getAppArgs
          logInfo m!"FEIT_MATRIX_RESULT {name}: {result}"
          logInfo m!"FEIT_MATRIX_DOMAIN_COUNT {name} {xs.size}"
          if suffix == `primeAction_theta || suffix == `graphAction_theta then
            let theta ← applyOriginal ``Feit.OddDOriginalPrescribedPrimeThetaR58.theta xs
            let action ← applyOriginal (ns ++
              (if suffix == `primeAction_theta then `primeAction else `graphAction)) xs
            let u ← lookupOriginal xs `u
            let au ← mkAppM ``DFunLike.coe #[action, u]
            let left ← mkAppM ``DFunLike.coe #[theta, au]
            let right ← mkAppM ``DFunLike.coe #[theta, u]
            unless ← isDefEq result (← mkEq left right) do
              throwError "Theta result changes SAME original psi/subgroup/action/witness {name}"
            logInfo m!"FEIT_MATRIX_EXACT_THETA_PASS {name}"
          if suffix == `primeCoefficient_apply then
            let coefficient ← applyOriginal (ns ++ `primeCoefficient) xs
            let x ← lookupOriginal xs `x
            let p ← lookupOriginal xs `p
            let left ← mkAppM ``DFunLike.coe #[coefficient, x]
            let right ← mkAppM ``HPow.hPow #[x, p]
            unless ← isDefEq result (← mkEq left right) do
              throwError "Prime coefficient result is not SAME x^p"
            logInfo m!"FEIT_MATRIX_EXACT_PRIME_POWER_PASS {name}"
          if suffix == `primeAction_trace || suffix == `primeAction_primeTrace ||
              suffix == `graphAction_trace || suffix == `graphAction_primeTrace then
            let actionName := ns ++
              (if suffix == `primeAction_trace || suffix == `primeAction_primeTrace
                then `primeAction else `graphAction)
            unless hasConstant args[1]! actionName &&
                hasConstant args[1]! ``Feit.AllCharacteristicCayleyR2.cayley &&
                hasConstant args[2]! ``Feit.AllCharacteristicCayleyR2.cayley &&
                hasConstant args[1]! ``Feit.CenteredJordanSumR2.shiftOperator &&
                hasConstant args[2]! ``Feit.CenteredJordanSumR2.shiftOperator do
              throwError "Trace result lost actual action/Cayley/shift occurrence {name}"
            if suffix == `primeAction_primeTrace || suffix == `graphAction_primeTrace then
              unless hasConstant args[1]! ``Algebra.trace && hasConstant args[2]! ``Algebra.trace do
                throwError "Prime trace result lost the actual field trace {name}"
            logInfo m!"FEIT_MATRIX_TRACE_OCCURRENCE_PASS {name}"
          if suffix == `primeCorrection_gram || suffix == `graphCorrection_gram then
            unless hasConstant args[1]! ``Feit.OddDOriginalOrthogonalOddChainsR58.gram &&
                hasConstant args[2]! ``Feit.OddDOriginalOrthogonalOddChainsR58.gram do
              throwError "Gram result lost original Gram definition {name}"
            if suffix == `primeCorrection_gram then
              unless hasConstant args[2]! (ns ++ `primeCoefficient) do
                throwError "D transporter result lost actual prime coefficient map"
            logInfo m!"FEIT_MATRIX_GRAM_OCCURRENCE_PASS {name}"

run_cmd do
  let moduleName := `Feit.OddDOriginalCanonicalMatrixGeneratorsR67
  let ns := moduleName
  let privateName := Lean.mkPrivateNameCore moduleName
  for suffix in #[`scalar_gram, `gram_coefficients, `correctedAmbient,
      `correctedAmbient_val, `scalar_conjugate_filtration, `corrected_positive,
      `finiteRestriction, `finiteRestriction_val, `scalar_fixes_shift,
      `half_sum, `corrected_trace] do
    let name := privateName (ns ++ suffix)
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing private original matrix provider {name}"
    logInfo m!"FEIT_MATRIX_PRIVATE_TYPE {name}: {info.type}"
    logInfo m!"FEIT_MATRIX_PRIVATE_VALUE {name}: {value}"
  for name in #[ns ++ `primeAction._proof_1, ns ++ `primeAction._proof_2,
      ns ++ `graphAction._proof_1] do
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing exact generated matrix proof {name}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
        !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Generated matrix proof contains placeholder/free variable {name}"
    liftTermElabM do
      unless ← isProp info.type do throwError "Generated matrix helper is not a proof {name}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    logInfo m!"FEIT_MATRIX_GENERATED_FLAGS {name} kind={kind} typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false"
    withScope (fun scope => { scope with opts := scope.opts.setBool `pp.proofs true }) do
      logInfo m!"FEIT_MATRIX_GENERATED_TYPE {name}: {info.type}"
      logInfo m!"FEIT_MATRIX_GENERATED_VALUE {name}: {value}"
    logInfo m!"FEIT_MATRIX_GENERATED_AXIOMS {name}: {← Lean.collectAxioms name}"
  for (name, dependencies) in #[
      (ns ++ `primeCoefficient, #[``FiniteField.frobeniusAlgEquivOfAlgebraic]),
      (ns ++ `primeCorrection, #[ns ++ `primeScalars, ``Feit.CenteredInvertibleCentralizerR3.scalarUnit]),
      (ns ++ `primeCorrection_gram, #[privateName (ns ++ `scalar_gram), privateName (ns ++ `gram_coefficients)]),
      (ns ++ `primeAction, #[privateName (ns ++ `finiteRestriction),
        privateName (ns ++ `correctedAmbient), ns ++ `primeAction._proof_1,
        ns ++ `primeAction._proof_2]),
      (ns ++ `primeAction._proof_2, #[privateName (ns ++ `corrected_positive), ns ++ `primeCorrection_gram]),
      (ns ++ `primeAction_trace, #[privateName (ns ++ `corrected_trace)]),
      (ns ++ `primeAction_primeTrace, #[ns ++ `primeAction_trace, ``Algebra.trace_eq_of_algEquiv]),
      (ns ++ `primeAction_theta, #[ns ++ `primeAction_primeTrace,
        ``Feit.OddDOriginalPrescribedPrimeThetaR58.theta_apply]),
      (ns ++ `graphCorrection, #[ns ++ `signScalars, ``Feit.CenteredInvertibleCentralizerR3.scalarUnit]),
      (ns ++ `graphCorrection_gram, #[privateName (ns ++ `scalar_gram)]),
      (ns ++ `graphCorrection_det, #[``Feit.CenteredInvertibleCentralizerR3.det_scalarUnit]),
      (ns ++ `graphAction, #[privateName (ns ++ `finiteRestriction), ns ++ `graphAction._proof_1]),
      (ns ++ `graphAction._proof_1, #[privateName (ns ++ `corrected_positive), ns ++ `graphCorrection_gram]),
      (ns ++ `graphAction_trace, #[privateName (ns ++ `corrected_trace)]),
      (ns ++ `graphAction_primeTrace, #[ns ++ `graphAction_trace]),
      (ns ++ `graphAction_theta, #[ns ++ `graphAction_primeTrace,
        ``Feit.OddDOriginalPrescribedPrimeThetaR58.theta_apply]),
      (privateName (ns ++ `corrected_trace), #[``Feit.MatrixFrobeniusCayleyR2.coefficient_cayley,
        ``Feit.AllCharacteristicCayleyR2.cayley_conjugate,
        ``Feit.TraceAdditiveCharacterTransportR2.matrixPairing_coefficients,
        ``Feit.TraceAdditiveCharacterTransportR2.matrixPairing_conjugate]),
      (privateName (ns ++ `corrected_positive), #[``Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram,
        ``Feit.LinearCoefficientAutomorphismsR3.coefficients_mem_iff])] do
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing required matrix-provider body {name}"
    for dependency in dependencies do
      unless hasConstant value dependency do
        throwError "Missing actual matrix-provider occurrence {dependency} in {name}"
      logInfo m!"FEIT_MATRIX_DIRECT_PROVIDER {name}: {dependency}"
  liftTermElabM do
    let info ← getConstInfo (privateName (ns ++ `correctedAmbient))
    let some value := info.value? (allowOpaque := true) | throwError "Missing correctedAmbient value"
    lambdaTelescope value fun xs body => do
      let c ← lookupOriginal xs `c
      let sigma ← lookupOriginal xs `sigma
      let lengths ← lookupOriginal xs `lengths
      let d ← mkAppM ``Feit.CenteredInvertibleCentralizerR3.scalarUnit #[lengths, c]
      let indexType ← mkAppM ``Feit.CenteredJordanSumR2.Index #[lengths]
      let fieldType ← lookupOriginal xs `F
      let coeff ← mkAppOptM ``Feit.MatrixGraphFrobeniusR3.coefficients
        #[some indexType, some fieldType, none, none, none, some sigma]
      let ambient ← inferType d
      let conjHom ← mkAppOptM ``MulAut.conj #[some ambient, none]
      let conj ← mkAppM ``DFunLike.coe #[conjHom, d]
      let expected ← mkAppM ``MulEquiv.trans #[coeff, conj]
      unless ← isDefEq body expected do
        throwError "Correction order is not coefficient map followed by Ad(D)"
      logInfo "FEIT_MATRIX_EXACT_CORRECTION_ORDER_PASS"
    let scalarInfo ← getConstInfo (ns ++ `primeScalars)
    let some scalarValue := scalarInfo.value? (allowOpaque := true) | throwError "Missing primeScalars"
    lambdaTelescope scalarValue fun xs body => do
      let p ← lookupOriginal xs `p
      let a ← lookupOriginal xs `a
      let ha ← lookupOriginal xs `ha
      let s ← lookupOriginal xs `s
      let unit ← mkAppM ``Units.mk0 #[mkApp a s, mkApp ha s]
      let subtraction ← mkAppM ``Nat.sub #[p, mkNatLit 1]
      let exponent ← mkAppM ``Nat.div #[subtraction, mkNatLit 2]
      let expected ← mkAppM ``HPow.hPow #[unit, exponent]
      unless ← isDefEq body expected do
        throwError "Field correction scalar is not SAME a(s)^((p-1)/2) unit"
      logInfo "FEIT_MATRIX_EXACT_CHAIN_SCALAR_PASS"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.OddDOriginalCanonicalMatrixGeneratorsR67
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing original matrix module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
  let mut count : Nat := 0
  for name in moduleData.constNames do
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true)
      | throwError "Unexpected missing stored matrix declaration {name}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
        !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Matrix module contains placeholder/free variable {name}"
    logInfo m!"FEIT_MATRIX_INVENTORY {name} typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false"
    count := count+1
  logInfo m!"FEIT_MATRIX_INVENTORY_COUNT {count}"
