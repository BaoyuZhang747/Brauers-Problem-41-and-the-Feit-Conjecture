import Feit.AxiomGate
import Feit.TrialityOriginalOrdinaryConclusionR58

/-! Focused first-own of the SAME selected ordinary full-stabilizer conclusion.
One selected theorem and direct-conclusion control; all module stored types
and available values, including generated/private declarations, are checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalOrdinaryConclusionR58.original_selected_ordinary_coprime] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalOrdinaryConclusionR58
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalOrdinaryConclusionR58.original_selected_ordinary_coprime
feit_report_type Feit.TrialityOriginalOrdinaryConclusionR58.original_selected_ordinary_coprime
#print Feit.TrialityOriginalOrdinaryConclusionR58.original_selected_ordinary_coprime

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalOrdinaryConclusionR58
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
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"

/-! Read the actual inferred radical binder through the theorem's literal
outer lets. This is a structural stored-expression display: no whnf, delta
reduction, new mathematical declaration, or repeated mathematical proof. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.TrialityOriginalOrdinaryConclusionR58.original_selected_ordinary_coprime
    let info ← getConstInfo target
    let required : Array Name := #[`D0, `E0, `R0, `choice, `H, `d, `a0, `E, `am, `bm, `hbm, `Nm, `Hm, `psiD, `Dd, `Ed, `hpower, `cU, `hcU, `skew, `hOrdinary]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Nat) := do
      match fuel with
      | 0 => throwError "Stored radical traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          withLocalDecl n bi t fun x => do
            if n == `hRadical then
              logInfo m!"FEIT_STORED_RADICAL_TYPE {target}: {t}"
            let result ← visit fuel (body.instantiate1 x)
            return (result.1, result.2 + if n == `hRadical then 1 else 0)
        | .letE n t value body nondep =>
          if required.contains n then
            logInfo m!"FEIT_STORED_RADICAL_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (if required.contains n then result.1.push n else result.1, result.2)
        | .mdata _ body => visit fuel body
        | _ => return (#[], 0)
    let (found, count) ← visit 256 info.type
    unless count == 1 do
      throwError "Expected exactly one stored hRadical binder, found {count}"
    for n in required do
      unless found.contains n do
        throwError "Missing literal ordinary context let {n}"
    logInfo m!"FEIT_STORED_RADICAL_CONTEXT_PASS {target}: one binder; all twenty-one literal context lets present"
