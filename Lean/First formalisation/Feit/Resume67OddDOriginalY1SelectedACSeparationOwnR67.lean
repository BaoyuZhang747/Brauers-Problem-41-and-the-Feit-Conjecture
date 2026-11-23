import Feit.AxiomGate
import Feit.OddDOriginalY1SelectedACSeparationR67

/-! Strict own of both original SAME-selected A/C callers.
Each has six flags, direct-conclusion rejection, individual original domains,
and nonreducing traversal of the selected/Uin/thetaN contexts before raw
geometry. Exact125/124 inputs, SAME xi/g/eM/beta, literal lowerInclusion and the
derived CF4 output and SAME finite-projector separation are exposed. All stored
values and exact cached providers are checked. No outcome is a public input. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation,
      `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY1SelectedACSeparationR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation
feit_report_type Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation
feit_report_type Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation
#print Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation
#print Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation,
      `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  liftTermElabM do
    for target in #[`Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation,
        `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation] do
      let info ← getConstInfo target
      let requiredContexts : Array Name := #[`selected, `Uin, `thetaN]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Nat) := do
        match fuel with
        | 0 => throwError "Stored selected-class traversal exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`xi, `hpos, `hposN, `htotal, `hscalar, `hlabel, `hmin, `hmult, `hirr, `hdim, `htrace, `eM, `chosen, `beta, `hsourcePositive, `hfour, `hvalues, `hseparate, `hpacket, `hfield, `hbetaB].contains n || requiredContexts.contains n then
              throwError "Unexpected supplied projector/selection outcome binder {n}"
            if n == `blockEnum then
              unless t.getAppFn.isConstOf ``Equiv do
                throwError "Expected the actual chain/block enumeration"
            if n == `hSquares then
              unless t.isForall do
                throwError "Expected only pointwise normalized generator squares"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_STORED_SELECTED_GIVEN_BINDER {n}: {t}"
              let result ← visit fuel (body.instantiate1 x)
              return (result.1, result.2 + 1)
          | .letE n t value body nondep =>
            if n == `selected then
              unless value.getAppFn.isConstOf `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass do
                throwError "The class is not the exact constructed Taylor-supported selector"
            logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONTEXT {n}: {t} := {value}"
            withLetDecl n t value (nondep := nondep) fun x => do
              let result ← visit fuel (body.instantiate1 x)
              return (result.1.push n, result.2)
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONCLUSION {target}: {e}"
            unless (← isProp e) do
              throwError "Expected the actual selected-class proposition"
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
                            let separation := tail.getAppArgs[1]!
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
      let (foundContexts, binderCount) ← visit 256 info.type
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one constructed selected-class context {n}"
      unless foundContexts.size == 3 do
        throwError "Expected exactly three constructed selected-class context lets"
      let expected := if target == `Feit.OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation then 125 else 124
      unless binderCount == expected do
        throwError "Expected exact original family/GIVEN and selected raw-geometry input binders"
      logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONTEXT_PASS {target}: {foundContexts.size} lets; {binderCount} forall binders; selected class is the constructed Taylor value"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1SelectedACSeparationR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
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

-- The precise cached helper constants are inspected without replaying their mathematics.
run_cmd do
  for (mod, user) in #[
      (`Feit.OddDOriginalProjectedPacketR55,
        `Feit.OddDOriginalProjectedPacketR55.projectedTrace),
      (`Feit.OddDOriginalProjectedPacketR55,
        `Feit.OddDOriginalProjectedPacketR55.projected_trace_formula),
      (`Feit.OddDOriginalProjectedPacketR55,
        `Feit.OddDOriginalProjectedPacketR55.projected_pairing_sum),
      (`Feit.OddDOriginalProjectorLineR59,
        `Feit.OddDOriginalProjectorLineR59.unitCharacter),
      (`Feit.OddDOriginalProjectorLineR59,
        `Feit.OddDOriginalProjectorLineR59.unit_pairing),
      (`Feit.OddDOriginalProjectorLineR59,
        `Feit.OddDOriginalProjectorLineR59.projectorValue_one_eq_finrank),
      (`Feit.OddDOriginalY1SelectedProjectorTransportR67,
        `Feit.OddDOriginalY1SelectedProjectorTransportR67.literal_full_projector_transport)] do
    let declaration := Lean.mkPrivateNameCore mod user
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing cached provider value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Cached provider contains placeholder/free variable {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    for axiomName in dependencies do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "Unexpected cached provider axiom {axiomName} in {declaration}"
    logInfo m!"FEIT_CACHED_PROVIDER_CHECKED {declaration}: {dependencies}"
    logInfo m!"FEIT_CACHED_PROVIDER_TYPE {declaration}: {info.type}"
