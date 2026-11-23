import Feit.AxiomGate
import Feit.ReeOriginalNormSelectedConstructionR63

/-! Focused first-own of the SAME R36 normalization and selected geometry.
All eight value-backed declarations have full selected and inventory checks.
Direct-conclusion controls apply to the three theorem exports and the chosen
normalization output. Data reconstruction and the Type-valued definition retain
full checks, but are not misclassified as supplied mathematical conclusions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.ReeOriginalNormSelectedConstructionR63.selectedData, `Feit.ReeOriginalNormSelectedConstructionR63.selectedParabolic, `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion, `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_mono, `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_fixed, `Feit.ReeOriginalNormSelectedConstructionR63.Normalization, `Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization, `Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeOriginalNormSelectedConstructionR63
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.selectedData
#print Feit.ReeOriginalNormSelectedConstructionR63.selectedData
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.selectedParabolic
#print Feit.ReeOriginalNormSelectedConstructionR63.selectedParabolic
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion
#print Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion
feit_assert_no_direct_conclusion_hypothesis Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_mono
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_mono
#print Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_mono
feit_assert_no_direct_conclusion_hypothesis Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_fixed
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_fixed
#print Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_fixed
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.Normalization
#print Feit.ReeOriginalNormSelectedConstructionR63.Normalization
feit_assert_no_direct_conclusion_hypothesis Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization
#print Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization
feit_assert_no_direct_conclusion_hypothesis Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry
feit_report_type Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry
#print Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry

/-! Structural stored-expression display adapted from the passed OrdinaryConclusion
audit. No whnf, delta reduction, new mathematical declaration or proof replay.
Every outer forall domain, any literal let value, and terminal result is displayed.
Every selection retains its exact original inputs. The selected geometry exposes
its eight constructed contexts, including the same chosenNormalization as W.
No supplied Normalization, selected return, stability or matched output is allowed. -/
run_cmd do
  liftTermElabM do
    for target in #[`Feit.ReeOriginalNormSelectedConstructionR63.selectedData, `Feit.ReeOriginalNormSelectedConstructionR63.selectedParabolic, `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion, `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_mono, `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_fixed, `Feit.ReeOriginalNormSelectedConstructionR63.Normalization, `Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization, `Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry] do
      let info ← getConstInfo target
      let requiredContexts : Array Name :=
        if target == `Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry then
          #[`W, `b, `sigmaPrime, `psiL, `D, `E, `i, `hF]
        else #[]
      let requiredInputs : Array Name :=
        if target == `Feit.ReeOriginalNormSelectedConstructionR63.selectedData then
          #[`k, `D0, `psi]
        else if target == `Feit.ReeOriginalNormSelectedConstructionR63.selectedParabolic then
          #[`K, `k, `D0, `F, `hQuotient, `E0, `psi]
        else if target == `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion then
          #[`K, `k, `D0, `F, `hQuotient, `E0]
        else if target == `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_mono then
          #[`K, `k, `D0, `F, `hQuotient, `E0]
        else if target == `Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_fixed then
          #[`K, `k, `D0, `F, `hQuotient, `E0]
        else if target == `Feit.ReeOriginalNormSelectedConstructionR63.Normalization then
          #[`K, `k, `D0, `F, `hQuotient, `E0, `sigma0, `tau0, `m, `y0]
        else if target == `Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization then
          #[`K, `k, `D0, `F, `hQuotient, `E0, `sigma0, `tau0, `m, `hRoot, `hDomainH, `hDomain0, `hLangStatement, `y0, `hTau, `Pnorm, `hWordNorm, `hInnerNorm]
        else
          #[`K, `k, `D0, `F, `hQuotient, `E0, `sigma0, `tau0, `m, `hRoot, `hDomainH, `hDomain0, `hLangStatement, `y0, `hTau, `Pnorm, `hWordNorm, `hInnerNorm, `d, `hd, `hdm]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`W, `b, `sigmaPrime, `psiL, `D, `E, `i, `hF,
                `hPower, `hPowerL, `hL, `hStability, `hRangeStable,
                `hSelectedGeometry, `hRaw, `hRadical, `hMatched].contains n then
              throwError "Unexpected supplied constructed witness/return/stability/outcome: {n}"
            if t.getAppFn'.isConstOf ``Feit.ReeOriginalNormSelectedConstructionR63.Normalization then
              throwError "Unexpected supplied Normalization premise: {n}"
            if t.getAppFn'.isConstOf ``Nonempty then
              if let some carrier := t.getAppArgs[0]? then
                if carrier.getAppFn'.isConstOf ``Feit.ReeOriginalNormSelectedConstructionR63.Normalization then
                  throwError "Unexpected supplied Nonempty Normalization premise: {n}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
              if requiredInputs.contains n then
                logInfo m!"FEIT_STORED_CITED_INPUT {n}: {t}"
              let result ← visit fuel (body.instantiate1 x)
              return (result.1, result.2.push n)
          | .letE n t value body nondep =>
            logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
            if target == `Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry && n == `W then
              unless value.getAppFn'.isConstOf ``Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization do
                throwError "The selected geometry W is not the actual chosenNormalization application"
              logInfo "FEIT_STORED_SAME_NORMALIZATION: W is the chosenNormalization application"
            withLetDecl n t value (nondep := nondep) fun x => do
              let result ← visit fuel (body.instantiate1 x)
              return (result.1.push n, result.2)
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
            if target == `Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization then
              unless e.getAppFn'.isConstOf ``Feit.ReeOriginalNormSelectedConstructionR63.Normalization do
                throwError "The chosen value lost its actual Normalization result type"
            if target == `Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry then
              unless e.getAppFn'.isConstOf ``Exists do
                throwError "The selected geometry must derive its existential return proofs"
            return (#[], #[])
      let (foundContexts, foundInputs) ← visit 256 info.type
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one literal original context let {n}"
      unless foundContexts.size == requiredContexts.size do
        throwError "Unexpected extra or missing literal construction contexts for {target}"
      for n in requiredInputs do
        unless (foundInputs.filter (· == n)).size == 1 do
          throwError "Expected exactly one original construction input binder {n}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all {requiredInputs.size} required inputs and {requiredContexts.size} constructed contexts present exactly once"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ReeOriginalNormSelectedConstructionR63] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

