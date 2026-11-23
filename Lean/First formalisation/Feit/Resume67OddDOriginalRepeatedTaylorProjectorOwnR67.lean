import Feit.AxiomGate
import Feit.OddDOriginalRepeatedTaylorProjectorR67

/-! Strict first-own for repeated determinant components and SAME-rho Taylor.
Eight public stored exports, four theorem controls, full selected types/bodies
and individual telescopes. The three original component-map fields remain
structural applicability, with no input inhabitant. Every module declaration,
including private/generated/macro declarations, is inventoried and checked.
Only intrinsic inductive/constructor/recursor declarations may lack a value. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.SignIndex,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.signSum,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.centralSign,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.component_card,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.component_frobenius,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.all_class_frobenius,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedTaylorProjectorR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedTaylorProjectorR67.component_card
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedTaylorProjectorR67.component_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedTaylorProjectorR67.all_class_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.SignIndex
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.SignIndex
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.signSum
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.signSum
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.centralSign
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.centralSign
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.component_card
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.component_card
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.component_frobenius
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.component_frobenius
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.all_class_frobenius
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.all_class_frobenius
feit_report_type Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total
#print Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total

#print Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput
#check Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput.mk

run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.SignIndex,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.signSum,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.centralSign,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.component_card,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.component_frobenius,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.all_class_frobenius,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

-- Raw outer traversal preserves every original binder and does not reduce terms.
run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total
    let info ← getConstInfo target
    let required : Array Name := #[`G, `rho, `O, `r, `hr, `s, `t, `Ac, `pc, `Fc, `hc,
      `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR,
      `hs, `hst, `Dcusp, `DA, `OG, `OH, `Ocusp, `g, `h, `c, `num, `den, `a,
      `hCusp, `hHook, `hg, `hh, `hOG, `hOH, `hJordan]
    let forbidden : Array Name := #[`hcard, `hCard, `horder, `hOrder, `htotal, `hTotal,
      `hdenominator, `hDenominator, `hIrreducible, `hMatched, `hUniqueOrbit]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Original repeated Taylor telescope exceeded 128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then
            throwError "Unexpected supplied repeated Taylor target outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            return (← visit fuel (body.instantiate1 x)).push n
        | .letE .. => throwError "Unexpected outer let in repeated Taylor theorem"
        | .mdata _ body => visit fuel body
        | _ =>
          unless e.getAppFn'.isConstOf `Eq && e.getAppArgs.size == 3 do
            throwError "Unexpected repeated Taylor terminal shape"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          return #[]
    let found ← visit 128 info.type
    unless found.size == 46 do
      throwError "Unexpected repeated Taylor forall count {found.size}, expected46"
    for n in required do
      unless (found.filter (· == n)).size == 1 do
        throwError "Expected exactly one original repeated Taylor binder {n}"
    logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={found.size}; required={required.size}; outerLets=0"

-- Raw provider checks, without unfolding, prove required applications occur.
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
          if fuel == 0 then
            throwError "Raw constant scan exceeded 65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ => if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj _ _ body => pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    let target := `Feit.OddDOriginalRepeatedTaylorProjectorR67.y1_global_projector_total
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing repeated Taylor value"
    let types ← constants s!"{target}:TYPE" info.type
    let values ← constants s!"{target}:VALUE" value
    let requiredType : Array Name := #[
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput,
      `Feit.OddDOriginalCuspDenominatorR59.OriginalCuspInput,
      `Feit.OddDOriginalCuspDenominatorR59.OriginalHookInput,
      `Feit.IsotypicStabilizerTraceR2.space]
    let requiredValue : Array Name := #[
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.component_card,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.component_frobenius,
      `Feit.OddDOriginalCuspDenominatorR59.y1_jordan_denominator,
      Lean.mkPrivateNameCore `Feit.OddDOriginalDistinctTaylorProjectorR59
        `Feit.OddDOriginalDistinctTaylorProjectorR59.induced_pairing_projector,
      Lean.mkPrivateNameCore `Feit.OddDOriginalDistinctTaylorProjectorR59
        `Feit.OddDOriginalDistinctTaylorProjectorR59.pairing_sum]
    for n in requiredType do
      unless types.contains n do throwError "Missing required original type constant {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing retained proof application {n}"
    logInfo m!"FEIT_REPEATED_TAYLOR_PROVIDER_PASS {target}: type={requiredType}; value={requiredValue}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedTaylorProjectorR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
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
