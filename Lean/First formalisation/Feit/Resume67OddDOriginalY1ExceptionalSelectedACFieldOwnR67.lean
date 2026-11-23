import Feit.AxiomGate
import Feit.OddDOriginalY1ExceptionalSelectedACFieldR67

/-! Strict own of the two original exceptional SAME-selected A/C field joins.
The retained original telescope/result checks are unchanged. There are nominal
272/271 forall domains and three constructed selected/Uin/thetaN lets; the
existing 320 outer-context bound is unchanged. Every module value is inspected.
Both reused private providers have exact expected types, eight raw flags,
and literal dependency-use checks in each public body. Their cached proofs are
not replayed or copied. Counts and actual stored typing remain fail-closed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field,
      `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_C_exceptional_exact_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let exactField := Lean.mkPrivateNameCore `Feit.OddDOriginalY1SelectedACExactFieldR67
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_central_anchor_exact_field
    let betaFormula := Lean.mkPrivateNameCore `Feit.OddDOriginalY1SelectedACUpperFieldR67
      `Feit.OddDOriginalY1SelectedACUpperFieldR67.same_beta_projector_value
    let separation := if declaration == `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field then
      `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation else
      `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation
    for provider in #[exactField, betaFormula, separation,
        `Feit.OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet] do
      unless (Expr.find? (fun e => e.isConstOf provider) value).isSome do
        throwError "Selected stored body does not use the exact required provider {provider}"
      logInfo m!"FEIT_REQUIRED_PROVIDER_USED {declaration}: {provider}"
    if (Expr.find? (fun e => e.isConstOf
        `Feit.OddDOriginalY1FullKappaPacketR67.original_full_kappa_packet) value).isSome then
      throwError "Exceptional source directly substituted the nonexceptional packet"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY1ExceptionalSelectedACFieldR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_C_exceptional_exact_field
feit_report_type Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field
feit_report_type Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_C_exceptional_exact_field
#print Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field
#print Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_C_exceptional_exact_field

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field,
      `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_C_exceptional_exact_field] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  liftTermElabM do
    for target in #[`Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field,
        `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_C_exceptional_exact_field] do
      let info ← getConstInfo target
      let requiredContexts : Array Name := #[`selected, `Uin, `thetaN]
      let requiredDual : Array Name := #[`ex_K, `ex_VD, `ex_VP, `ex_CD, `ex_CP, `ex_HD, `ex_HP, `ex_D, `ex_Dtilde, `ex_HO, `ex_HJ, `ex_O, `ex_J, `ex_f, `ex_c, `ex_x, `ex_hc, `ex_hCuspidal, `ex_ζ, `ex_hζ, `ex_hq, `ex_first, `ex_QD, `ex_QP, `ex_BD, `ex_BP, `ex_SOD, `ex_SOP, `ex_cliffD, `ex_cliffP, `ex_hCliffD, `ex_hCliffP, `ex_ID, `ex_IP, `ex_B, `ex_hQdiagonal, `ex_reflection, `ex_hReflection, `ex_hEvenWord, `ex_b, `ex_bPrime, `ex_T, `ex_R, `ex_hB, `ex_hPrime, `ex_hT, `ex_hFactor, `ex_sigmaScalar, `ex_hSigma, `ex_sigmaV, `ex_hSigmaB, `ex_FqNat, `ex_F0Nat, `ex_FNat, `ex_FH, `ex_hFqNat, `ex_hSpinNatural, `ex_tNat, `ex_hS, `ex_hSPlus, `ex_hSMinus, `ex_hSE, `ex_hSJ, `ex_hF0, `ex_hF, `ex_piNat, `ex_piSC, `ex_hNaturalDualSquare, `ex_hKernelCentral, `ex_hPiMinus, `ex_F, `ex_hSpinDual, `ex_sDual, `ex_hParameter, `ex_z0, `ex_omega, `ex_hz02, `ex_hz0ne, `ex_iN, `ex_hInjectiveN, `ex_FPrimal, `ex_hFixedPointsN, `ex_iNZ, `ex_hCentreInclusion, `ex_E, `ex_hEUnit, `ex_hEOrthogonal, `ex_volumeCoeff, `ex_hVolume, `ex_FZ, `ex_hCentralFrobenius, `ex_rootFDual, `ex_rootFPrimal, `ex_hRootFDual, `ex_hRootFPrimal, `ex_hRootFAdjoint, `ex_finitePair, `ex_pair, `ex_hDescent, `ex_hCanonical, `ex_hDuality, `ex_Ftilde, `ex_q, `ex_hqF, `ex_sTilde, `ex_hqs, `ex_hFsTilde, `ex_Rfixed, `ex_hRfixed, `ex_orthogonal, `ex_typeA, `ex_hOrthogonal, `ex_hTypeA, `ex_cusp, `ex_staircase, `ex_hCuspRat, `ex_hStaircaseRat, `ex_coefficientO, `ex_coefficientJ, `ex_hCoefficientO, `ex_hCoefficientJ, `ex_lineEquiv, `ex_character, `ex_hG, `ex_hN, `ex_hcomplex, `ex_hSV, `ex_hCentral, `ex_hrho]
      let requiredOriginal : Array Name :=
        if target == `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field then
          #[`G, `rho, `O, `r, `hr, `s, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `Dcusp, `DA, `OG, `OH, `Ocusp, `g, `h, `c, `num, `den, `a, `hCusp, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `N, `hUN, `chi, `hchi, `H, `T, `j, `FH, `FT, `FZ, `hFZ, `hjF, `model, `hN, `Ubar, `hU, `Pbar, `EH, `hEP, `hRadicalNormal, `S, `Fq, `K, `lengths, `coeff, `hcoeff, `hodd, `piK, `piF, `rootCount, `x, `y, `scale, `hroot, `hj, `p, `psi, `htwo, `Xmatrix, `hcentral, `hformula, `A, `zH, `minusOne, `volumeH, `cliff, `generator, `FA, `delta, `hVolume, `hSigned, `hzH, `hz, `hnegative, `hPerfect, `hSimple, `hcentre, `hpsi, `n, `hn, `hChainDimension, `hBlockMultiplicity, `hX, `blockEnum, `hSquares, `caseSign, `hCase]
        else
          #[`G, `rho, `O, `r, `hr, `s, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `Dcusp, `DA, `OG, `OH, `Ocusp, `g, `h, `c, `num, `den, `a, `hCusp, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `N, `hUN, `chi, `hchi, `H, `T, `j, `FH, `FT, `FZ, `hFZ, `hjF, `model, `hN, `Ubar, `hU, `Pbar, `EH, `hEP, `hRadicalNormal, `S, `Fq, `K, `lengths, `coeff, `hcoeff, `hodd, `piK, `piF, `rootCount, `x, `y, `scale, `hroot, `hj, `p, `psi, `htwo, `Xmatrix, `hcentral, `hformula, `A, `zH, `minusOne, `volumeH, `cliff, `generator, `FA, `delta, `hVolume, `hSigned, `hzH, `hz, `hnegative, `hPerfect, `hSimple, `hcentre, `hpsi, `n, `hn, `hChainDimension, `hBlockMultiplicity, `hX, `blockEnum, `hSquares, `hCase]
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
            if #[`xi, `hpos, `hposN, `htotal, `hscalar, `hlabel, `hmin, `hmult, `hirr, `hdim, `htrace, `eM, `chosen, `beta, `hsourcePositive, `hfour, `hvalues, `hseparate, `hpacket, `hfield, `hbetaB, `hpacketFour, `hchiK, `hbetaK, `sigma, `hTwist, `hAnchor, `hreverse, `hpacketKappa, `hfix, `ex_hChargeSquare, `ex_hs4, `ex_hpacket, `ex_hmod, `ex_hNatDelta, `hfields].contains n || requiredContexts.contains n then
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
            for n in requiredOriginal ++ requiredDual do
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
            let originalCount : Nat := if target == `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field then 125 else 124
            logInfo m!"FEIT_EXACT_FIELD_INPUT_GROUPS original={originalCount} dual=147 shared=p/s/G/N/rho/chi/hchi contexts=3"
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
      unless foundContexts.size == 3 do
        throwError "Expected exactly three constructed original context lets"
      let expected := if target == `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67.same_selected_case_A_exceptional_exact_field then 272 else 271
      unless binderCount == expected do
        throwError "Expected exact original family/GIVEN and selected raw-geometry input binders"
      logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONTEXT_PASS {target}: {foundContexts.size} lets; {binderCount} forall binders; selected class is the constructed Taylor value"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1ExceptionalSelectedACFieldR67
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


-- Exact cached private providers: expected complete types and actual use above.
open Feit
open Feit.SelectorStabilizerGeometryR2 Feit.SourceSelectorCoverR2
open Feit.OddDOriginalSpinRadicalThetaR58 Feit.OddDOriginalSpinRadicalProperR58
open Feit.OddDOriginalProjectorSeparationR54
run_cmd do
  liftTermElabM do
    let anchorName := Lean.mkPrivateNameCore `Feit.OddDOriginalY1SelectedACExactFieldR67
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_central_anchor_exact_field
    let betaName := Lean.mkPrivateNameCore `Feit.OddDOriginalY1SelectedACUpperFieldR67
      `Feit.OddDOriginalY1SelectedACUpperFieldR67.same_beta_projector_value
    let expectedAnchor ← Lean.Elab.Term.elabTerm (← `(term|
        ∀ {N B : Type} [Group N] [Finite N] [Group B]
            (chi : Irr N) (U : Subgroup N) (theta : Irr U)
            (hBrauerN : BrauerRealisationInput N) (packet : Set (Irr N))
            (p : ℕ) (beta : Irr (originalLower U theta))
            (f : B →* originalLower U theta)
            (hthetaField : theta.field = cyclotomicField p)
            (hformula : ∀ m : originalLower U theta,
              beta.closureValue m = projectorValue U theta chi m.val)
            (hmult : characterInnerProduct (beta : originalLower U theta → ℂ)
              (fun m => chi m.val) = 1)
            (hlower : cyclotomicField p ≤ beta.field)
            (hupper : beta.field ≤ chi.field ⊔ cyclotomicField p)
            (hseparate : ∀ tau : Irr N, tau ∈ packet →
              (∀ b, projectorValue U theta tau (f b).val =
                projectorValue U theta chi (f b).val) → tau = chi)
            (hpacketKappa : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
              (∀ z : Subgroup.center N,
                sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure) =
                  (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure)) →
              Irr.galoisConjugate hBrauerN sigma chi ∈ packet),
            chi.field ≤ beta.field ∧ beta.field = chi.field ⊔ cyclotomicField p)) none
    let expectedBeta ← Lean.Elab.Term.elabTerm (← `(term|
        ∀ {N : Type} [Group N] [Finite N]
            (chi : Irr N) (U : Subgroup N) (theta : Irr U)
            (beta : Irr (originalLower U theta))
            (hirr : Representation.IsIrreducible
              (betaRepresentation chi.realization.representation U theta))
            (hdegree : theta.degree = 1)
            (hbetaTrace : ∀ m, beta m =
              (betaRepresentation chi.realization.representation U theta).character m)
            (m : originalLower U theta),
            beta.closureValue m = projectorValue U theta chi m.val)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expectedAnchor ← instantiateMVars expectedAnchor
    let expectedBeta ← instantiateMVars expectedBeta
    unless !expectedAnchor.hasMVar && !expectedAnchor.hasFVar &&
        !expectedBeta.hasMVar && !expectedBeta.hasFVar do
      throwError "Expected closed fully elaborated provider types"
    for entry in #[(anchorName, expectedAnchor), (betaName, expectedBeta)] do
      let declaration := entry.1
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing retained private provider value {declaration}"
      unless info.levelParams.isEmpty do
        throwError "Unexpected universe parameters on exact Type-zero helper {declaration}"
      unless ← isDefEq info.type entry.2 do
        throwError "Cached private provider type differs from complete expected type {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
          !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar do
        throwError "Retained private provider contains placeholder/free variable {declaration}"
      logInfo m!"FEIT_PROVIDER_CHECKED {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
      logInfo m!"FEIT_PROVIDER_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_PROVIDER_EXACT_TYPE_PASS {declaration}: zero universe parameters"
