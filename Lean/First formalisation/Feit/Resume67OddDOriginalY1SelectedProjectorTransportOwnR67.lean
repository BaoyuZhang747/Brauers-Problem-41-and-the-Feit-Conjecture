import Feit.AxiomGate
import Feit.OddDOriginalY1SelectedProjectorTransportR67

/-! Strict own of the GIVEN character over the SAME selected class.
One stored theorem, six flags, one rejection control and an individual
telescope. A nonreducing traversal checks the literal selector and three
constructed contexts, the SAME two witnesses and the new literal lower
equivalence, ambient-value law, full trace identity and finrank identity.
Every private, instance and generated stored value is mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY1SelectedProjectorTransportR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport
feit_report_type Feit.OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport
#print Feit.OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport
    let info ← getConstInfo target
    let requiredContexts : Array Name := #[`selected, `Uin, `thetaN]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Nat) := do
      match fuel with
      | 0 => throwError "Stored selected-class traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`xi, `hpos, `hposN, `htotal, `hscalar, `hlabel, `hmin, `hmult, `hirr, `hdim, `htrace, `eM].contains n || requiredContexts.contains n then
            throwError "Unexpected supplied projector/selection outcome binder {n}"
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
                  for index in [:2] do
                    unless transport.getAppFn.isConstOf ``And && transport.getAppArgs.size == 2 do
                      throwError "Expected ambient-value, trace and dimension clauses"
                    let clause := transport.getAppArgs[0]!
                    unless clause.isForall do
                      throwError "Expected pointwise ambient-value or projector trace"
                    logInfo m!"FEIT_SELECTED_PROJECTOR_TRANSPORT_CLAUSE {index}: {clause}"
                    transport := transport.getAppArgs[1]!
                  unless transport.getAppFn.isConstOf ``Eq do
                    throwError "Expected exact projector finrank identity"
                  logInfo m!"FEIT_SELECTED_PROJECTOR_TRANSPORT_CLAUSE 2: {transport}"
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
    unless binderCount == 49 do
      throwError "Expected the unchanged 49 original family/GIVEN input binders"
    logInfo m!"FEIT_STORED_SELECTED_GIVEN_CONTEXT_PASS {target}: {foundContexts.size} lets; {binderCount} forall binders; selected class is the constructed Taylor value"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1SelectedProjectorTransportR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
