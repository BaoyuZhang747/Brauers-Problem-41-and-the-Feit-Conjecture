import Feit.AxiomGate
import Feit.OddDOriginalY1CaseBSaturationR66

/-! Focused own for one constructed supported class and Case-B saturation.
Two stored exports, twelve flags, one theorem control, one non-Prop selector
check and two individual telescopes. The nonreducing six-let traversal keeps
the SAME selector/projector/raw geometry visible. Every stored module value
is checked, including private proofs, instances and generated declarations. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass,
      `Feit.OddDOriginalY1CaseBSaturationR66.original_selected_case_b_saturation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY1CaseBSaturationR66
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1CaseBSaturationR66.original_selected_case_b_saturation
feit_report_type Feit.OddDOriginalY1CaseBSaturationR66.supportedClass
#print Feit.OddDOriginalY1CaseBSaturationR66.supportedClass
feit_report_type Feit.OddDOriginalY1CaseBSaturationR66.original_selected_case_b_saturation
#print Feit.OddDOriginalY1CaseBSaturationR66.original_selected_case_b_saturation

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass,
      `Feit.OddDOriginalY1CaseBSaturationR66.original_selected_case_b_saturation] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass
    forallTelescope info.type fun _ conclusion => do
      let proposition ← isProp conclusion
      logInfo m!"FEIT_SUPPORTED_CLASS_KIND isProp={proposition} result={conclusion}"
      if proposition then
        throwError "The supported class must retain its actual Subtype value"
      unless conclusion.getAppFn.isConstOf ``Subtype do
        throwError "Expected the constructed supported-class Subtype"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY1CaseBSaturationR66.original_selected_case_b_saturation
    let info ← getConstInfo target
    let requiredContexts : Array Name := #[`selected, `Uin, `thetaN, `Wc, `zB, `lambdaB]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Nat) := do
      match fuel with
      | 0 => throwError "Stored Case-B traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hpos, `hposN, `htotal, `hscalar, `hlabel, `hmin, `hmult].contains n || requiredContexts.contains n then
            throwError "Unexpected supplied projector/selection outcome binder {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_CASE_B_BINDER {n}: {t}"
            let result ← visit fuel (body.instantiate1 x)
            return (result.1, result.2 + 1)
        | .letE n t value body nondep =>
          if n == `selected then
            unless value.getAppFn.isConstOf `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass do
              throwError "The class is not the exact constructed Taylor-supported selector"
          logInfo m!"FEIT_STORED_CASE_B_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (result.1.push n, result.2)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_STORED_CASE_B_CONCLUSION {target}: {e}"
          unless (← isProp e) && e.getAppFn.isConstOf ``Eq do
            throwError "Expected the final literal projector-dimension equality"
          return (#[], 0)
    let (foundContexts, binderCount) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one constructed Case-B context {n}"
    unless foundContexts.size == 6 do
      throwError "Expected exactly six constructed Case-B context lets"
    logInfo m!"FEIT_STORED_CASE_B_CONTEXT_PASS {target}: {foundContexts.size} lets; {binderCount} forall binders; selected class is the constructed Taylor value"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1CaseBSaturationR66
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
