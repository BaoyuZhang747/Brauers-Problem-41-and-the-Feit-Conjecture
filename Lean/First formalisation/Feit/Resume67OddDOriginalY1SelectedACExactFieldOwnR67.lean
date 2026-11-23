import Feit.AxiomGate
import Feit.OddDOriginalY1SelectedACExactFieldR67

/-! Strict own of both original SAME-selected A/C exact-field callers.
All selected TYPE/VALUE placeholder and free-variable flags are rejected;
ordinary direct-conclusion controls and an unfiltered module inventory apply.
The nonreducing OUTER traversal has a 320-binder/context bound solely because
the combined original+dual statements have267/266 foralls and9 constructed lets.
No heartbeat/runtime/memory/raw-expression graph cap changes. Every individual
domain/context and final SAME-chi/SAME-beta field equality is printed; counts
fail closed. FullKappa's six original contexts remain definitions, not inputs.
The three reused private providers are separately checked and typed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field,
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_C_exact_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY1SelectedACExactFieldR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_C_exact_field
feit_report_type Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field
feit_report_type Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_C_exact_field
#print Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field
#print Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_C_exact_field

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field,
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_C_exact_field] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  liftTermElabM do
    for target in #[`Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field,
        `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_C_exact_field] do
      let info ← getConstInfo target
      let requiredContexts : Array Name := #[`selected, `Uin, `thetaN,
        `fk_P, `fk_W, `fk_k, `fk_h, `fk_g, `fk_r]
      let requiredDual : Array Name := #[`fk_K, `fk_f, `fk_ζ, `fk_hζ, `fk_hq, `fk_c, `fk_first, `fk_hc, `fk_V, `fk_B, `fk_Q, `fk_hQ, `fk_hPermQ, `fk_SO, `fk_hSO, `fk_reflection, `fk_hReflection, `fk_A, `fk_iota, `fk_hIota, `fk_hSquare, `fk_hAnti, `fk_H, `fk_cliff, `fk_hCliff, `fk_zDual, `fk_hScalar, `fk_natCover, `fk_hNatural, `fk_hEvenWord, `fk_b, `fk_T, `fk_bPrime, `fk_R, `fk_hB, `fk_hT, `fk_hPrime, `fk_hFactor, `fk_FqSpin, `fk_Phi, `fk_hPhiScalar, `fk_hPhiBasis, `fk_hCliffF, `fk_σ, `fk_hσ, `fk_σV, `fk_hσB, `fk_FqNat, `fk_hFqNat, `fk_hCoverF, `fk_tNat, `fk_hS, `fk_hSPlus, `fk_hSMinus, `fk_hSE, `fk_hSJ, `fk_D, `fk_pi, `fk_hPiMinus, `fk_sDual, `fk_hParameter, `fk_x, `fk_tau, `fk_hCuspidal, `fk_hcase, `fk_F0Nat, `fk_FNat, `fk_F, `fk_hs4, `fk_Dtilde, `fk_Ftilde, `fk_q, `fk_hfixedLift, `fk_hkernelCentral, `fk_sTilde, `fk_hqs, `fk_hFsTilde, `fk_Rdual, `fk_hRdual, `fk_hcommon, `fk_Tdual, `fk_hsT, `fk_hkernelT, `fk_isMaxSplit, `fk_hTdual, `fk_hTtransport, `fk_hGM, `fk_O, `fk_J, `fk_HO, `fk_HJ, `fk_orthogonal, `fk_typeA, `fk_hOrthogonal, `fk_hTypeA, `fk_graph, `fk_graphGroup, `fk_hGraph, `fk_dual, `fk_hDual, `fk_cusp, `fk_staircase, `fk_hCuspGraph, `fk_hCuspRat, `fk_hStaircaseRat, `fk_coefficientO, `fk_coefficientJ, `fk_coefficientTuple, `fk_hCoefficientO, `fk_hCoefficientJ, `fk_hCoefficientTuple, `fk_transport, `fk_hTransport, `fk_lineEquiv, `fk_character, `fk_hG, `fk_hN, `fk_z0, `fk_omega, `fk_hz02, `fk_hz0ne, `fk_hcomplex, `fk_hSV, `fk_hConjugation, `fk_hCentral, `fk_hrho, `fk_hF0, `fk_hF, `fk_hFDual]
      let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
        let some pair := xs.find? (fun pair => pair.1 == n)
          | throwError "Missing SAME-object input {n}"
        return pair.2
      let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) : MetaM (Array Name × Nat) := do
        match fuel with
        | 0 => throwError "Stored selected-class traversal exceeded its 320 outer-binder/context bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`xi, `hpos, `hposN, `htotal, `hscalar, `hlabel, `hmin, `hmult, `hirr, `hdim, `htrace, `eM, `chosen, `beta, `hsourcePositive, `hfour, `hvalues, `hseparate, `hpacket, `hfield, `hbetaB, `hpacketFour, `hchiK, `hbetaK, `sigma, `hTwist, `hAnchor, `hreverse, `hpacketKappa, `hfix].contains n || requiredContexts.contains n then
              throwError "Unexpected supplied projector/selection outcome binder {n}"
            if n == `blockEnum then
              unless t.getAppFn.isConstOf ``Equiv do
                throwError "Expected the actual chain/block enumeration"
            if n == `hSquares then
              unless t.isForall do
                throwError "Expected only pointwise normalized generator squares"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_STORED_SELECTED_GIVEN_BINDER {n}: {t}"
              let result ← visit fuel (body.instantiate1 x) (xs.push (n, x))
              return (result.1, result.2 + 1)
          | .letE n t value body nondep =>
            if n == `selected then
              unless value.getAppFn.isConstOf `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass do
                throwError "The class is not the exact constructed Taylor-supported selector"
            logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONTEXT {n}: {t} := {value}"
            withLetDecl n t value (nondep := nondep) fun x => do
              let result ← visit fuel (body.instantiate1 x) (xs.push (n, x))
              return (result.1.push n, result.2)
          | .mdata _ body => visit fuel body xs
          | _ =>
            logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONCLUSION {target}: {e}"
            unless (← isProp e) do
              throwError "Expected the actual selected-class proposition"
            for n in requiredDual ++ #[`p, `s, `G, `N, `rho, `chi, `hchi] do
              unless (xs.filter (fun pair => pair.1 == n)).size == 1 do
                throwError "Expected exactly one original or shared named domain {n}"
            let actualChi ← get xs `chi
            let actualP ← get xs `p
            let actualRho ← get xs `rho
            let actualN ← get xs `N
            let inclusion ← mkAppM ``Subgroup.subtype #[actualN]
            let actualAbove ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, actualChi, actualRho]
            unless ← isDefEq (← inferType (← get xs `hchi)) actualAbove do
              throwError "hchi is not occurrence of GIVEN chi under SAME rho"
            let originalCount : Nat := if target == `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field then 125 else 124
            logInfo m!"FEIT_EXACT_FIELD_INPUT_GROUPS original={originalCount} dual=142 shared=p/s/G/N/rho/chi/hchi contexts=3+6"
            let rec checkWitnesses (left : Nat) (result : Expr) : MetaM Unit := do
              match left with
              | 0 =>
                let mut tail := result
                for index in [:4] do
                  unless tail.getAppFn.isConstOf ``And && tail.getAppArgs.size == 2 do
                    throwError "Expected four retained parent facts before transport"
                  let clause := tail.getAppArgs[0]!
                  logInfo m!"FEIT_SELECTED_GIVEN_CLAUSE {index}: {clause}"
                  if index == 3 then
                    unless clause.getAppFn.isConstOf ``LT.lt do
                      throwError "Expected positivity of the SAME explicit image projector"
                  tail := tail.getAppArgs[1]!
                unless tail.getAppFn.isConstOf ``Exists && tail.getAppArgs.size == 2 do
                  throwError "Expected constructed literal lower equivalence"
                match tail.getAppArgs[1]! with
                | .lam n ty body bi =>
                  unless ty.getAppFn.isConstOf ``MulEquiv do
                    throwError "Expected actual lower group equivalence output"
                  withLocalDecl n bi ty fun witness => do
                    logInfo m!"FEIT_SELECTED_PROJECTOR_LOWER_EQUIV {n}: {ty}"
                    let mut transport := body.instantiate1 witness
                    for index in [:4] do
                      unless transport.getAppFn.isConstOf ``And && transport.getAppArgs.size == 2 do
                        throwError "Expected ambient-value, trace, dimension and irreducibility clauses"
                      let clause := transport.getAppArgs[0]!
                      if index < 2 then
                        unless clause.isForall do
                          throwError "Expected pointwise ambient-value or projector trace"
                      if index == 2 then
                        unless clause.getAppFn.isConstOf ``Eq do
                          throwError "Expected exact projector finrank identity"
                      if index == 3 then
                        unless clause.getAppFn.isConstOf ``Representation.IsIrreducible do
                          throwError "Expected derived target projector irreducibility"
                      logInfo m!"FEIT_SELECTED_AC_TRANSPORT_CLAUSE {index}: {clause}"
                      transport := transport.getAppArgs[1]!
                    unless transport.getAppFn.isConstOf ``Exists && transport.getAppArgs.size == 2 do
                      throwError "Expected canonical target beta as output"
                    match transport.getAppArgs[1]! with
                    | .lam bn bt bb bbi =>
                      unless bt.getAppFn.isConstOf ``Feit.Irr do
                        throwError "Expected actual lower irreducible character beta"
                      withLocalDecl bn bbi bt fun beta => do
                        logInfo m!"FEIT_SELECTED_AC_BETA {bn}: {bt}"
                        let mut result := bb.instantiate1 beta
                        for index in [:8] do
                          unless result.getAppFn.isConstOf ``And && result.getAppArgs.size == 2 do
                            throwError "Expected all eight canonical-beta conclusions"
                          let clause := result.getAppArgs[0]!
                          if index == 0 then
                            unless clause.getAppFn.isConstOf ``LT.lt do
                              throwError "Expected literal lower properness"
                          if index == 3 then
                            unless clause.isForall do
                              throwError "Expected canonical full projector trace"
                          if index == 7 then
                            unless clause.getAppFn.isConstOf ``LE.le do
                              throwError "Expected retained target beta upper field bound"
                          logInfo m!"FEIT_SELECTED_AC_BETA_CLAUSE {index}: {clause}"
                          result := result.getAppArgs[1]!
                        match result with
                        | .letE n t value body nondep =>
                          unless n == `iE0 && value.getAppFn.isConstOf
                              `Feit.OddDOriginalFixedVolumeLowerR59.lowerInclusion do
                            throwError "Expected the literal original lowerInclusion result context"
                          logInfo m!"FEIT_SELECTED_AC_FINITE_CONTEXT {n}: {t} := {value}"
                          withLetDecl n t value (nondep := nondep) fun iE0 => do
                            let finalResult := body.instantiate1 iE0
                            unless finalResult.getAppFn.isConstOf ``And && finalResult.getAppArgs.size == 2 do
                              throwError "Expected literal ambient image law and finite CF4 values"
                            let imageLaw := finalResult.getAppArgs[0]!
                            let tail := finalResult.getAppArgs[1]!
                            unless tail.getAppFn.isConstOf ``And && tail.getAppArgs.size == 2 do
                              throwError "Expected retained finite values and derived separation"
                            let values := tail.getAppArgs[0]!
                            let finalFields := tail.getAppArgs[1]!
                            unless finalFields.getAppFn.isConstOf ``And && finalFields.getAppArgs.size == 2 do
                              throwError "Expected separation followed by derived reverse inclusion and exact field"
                            let separation := finalFields.getAppArgs[0]!
                            let fields := finalFields.getAppArgs[1]!
                            unless fields.getAppFn.isConstOf ``And && fields.getAppArgs.size == 2 do
                              throwError "Expected exactly the two appended original field conclusions"
                            let chiField ← mkAppM ``Feit.Irr.field #[actualChi]
                            let betaField ← mkAppM ``Feit.Irr.field #[beta]
                            let primeField ← mkAppM ``Feit.cyclotomicField #[actualP]
                            let compositum ← mkAppM ``Max.max #[chiField, primeField]
                            let expectedReverse ← mkAppM ``LE.le #[chiField, betaField]
                            let expectedEquality ← mkEq betaField compositum
                            unless ← isDefEq fields.getAppArgs[0]! expectedReverse do
                              throwError "Reverse inclusion is not GIVEN chi.field <= SAME beta.field"
                            unless ← isDefEq fields.getAppArgs[1]! expectedEquality do
                              throwError "Final equality is not SAME beta.field = GIVEN chi.field sup CFp"
                            logInfo m!"FEIT_SELECTED_AC_REVERSE_FIELD {fields.getAppArgs[0]!}"
                            logInfo m!"FEIT_SELECTED_AC_EXACT_FIELD {fields.getAppArgs[1]!}"
                            unless imageLaw.isForall && values.isForall && separation.isForall do
                              throwError "Expected pointwise original subgroup conclusions"
                            logInfo m!"FEIT_SELECTED_AC_FINITE_AMBIENT {imageLaw}"
                            logInfo m!"FEIT_SELECTED_AC_FINITE_VALUES {values}"
                            logInfo m!"FEIT_SELECTED_AC_FINITE_SEPARATION {separation}"
                            forallTelescope separation fun assumptions result => do
                              unless assumptions.size == 3 do
                                throwError "Expected only competitor, actual packet membership and finite projector comparison"
                              for index in [:assumptions.size] do
                                let assumption := assumptions[index]!
                                let assumptionType ← inferType assumption
                                if index == 0 then
                                  unless assumptionType.getAppFn.isConstOf ``Feit.Irr do
                                    throwError "Expected actual irreducible competitor"
                                if index == 1 then
                                  unless assumptionType.getAppFn.isConstOf ``Feit.Irr.LiesAbove do
                                    throwError "Expected actual SAME rho restriction occurrence"
                                if index == 2 then
                                  unless assumptionType.isForall do
                                    throwError "Expected comparison at every SAME finite-image element"
                                logInfo m!"FEIT_SELECTED_AC_SEPARATION_BINDER {index}: {assumption} : {assumptionType}"
                              unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
                                throwError "Expected derived equality to GIVEN chi"
                              unless result.getAppArgs[1]! == assumptions[0]! do
                                throwError "Separation does not identify the actual competitor"
                              unless ← isDefEq result.getAppArgs[2]! actualChi do
                                throwError "Separation RHS is not the actual GIVEN chi"
                              logInfo m!"FEIT_SELECTED_AC_SEPARATION_RESULT {result}"
                        | _ => throwError "Expected constructed finite subgroup image context"
                    | _ => throwError "Expected beta existential predicate lambda"
                | _ => throwError "Expected literal lower equivalence existential lambda"
              | count + 1 =>
                unless result.getAppFn.isConstOf ``Exists && result.getAppArgs.size == 2 do
                  throwError "Expected xi and g as existential outputs"
                match result.getAppArgs[1]! with
                | .lam n ty body bi =>
                  withLocalDecl n bi ty fun witness => do
                    logInfo m!"FEIT_SELECTED_GIVEN_WITNESS {n}: {ty}"
                    checkWitnesses count (body.instantiate1 witness)
                | _ => throwError "Expected a stored existential predicate lambda"
            checkWitnesses 2 e
            return (#[], 0)
      let (foundContexts, binderCount) ← visit 320 info.type #[]
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one constructed selected-class context {n}"
      unless foundContexts.size == 9 do
        throwError "Expected exactly nine constructed original context lets"
      let expected := if target == `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field then 267 else 266
      unless binderCount == expected do
        throwError "Expected exact original family/GIVEN and selected raw-geometry input binders"
      logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONTEXT_PASS {target}: {foundContexts.size} lets; {binderCount} forall binders; selected class is the constructed Taylor value"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1SelectedACExactFieldR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module stored value contains a placeholder/free variable: {declaration}"
      logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        logInfo m!"FEIT_INTRINSIC_TYPE_ONLY {declaration}"
      | _ => throwError "Missing complete-inventory value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"


-- Exact retained private providers: no replay and no substituted declaration.
run_cmd do
  for declaration in #[
      Lean.mkPrivateNameCore `Feit.OddDOriginalBetaAnchorMatchedR57
        `Feit.OddDOriginalBetaAnchorMatchedR57.centerPoint,
      Lean.mkPrivateNameCore `Feit.OddDOriginalBetaAnchorMatchedR57
        `Feit.OddDOriginalBetaAnchorMatchedR57.central_anchor,
      Lean.mkPrivateNameCore `Feit.OddDOriginalY1SelectedACUpperFieldR67
        `Feit.OddDOriginalY1SelectedACUpperFieldR67.same_beta_projector_value] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing retained private provider value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Retained private provider contains placeholder/free variable {declaration}"
    logInfo m!"FEIT_PROVIDER_CHECKED {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_PROVIDER_TYPE {declaration}: {info.type}"
