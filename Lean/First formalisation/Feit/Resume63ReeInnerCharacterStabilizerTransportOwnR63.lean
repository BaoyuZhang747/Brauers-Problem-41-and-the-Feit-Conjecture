import Feit.AxiomGate
import Feit.ReeInnerCharacterStabilizerTransportR63

/-! Focused first-own of SAME-character full-generator stabilizer transport.
Two selections: the actual stabilizer equivalence and its cardinality theorem.
The literal outer forall/let telescopes expose every input and terminal result
without reduction; strict unfiltered inventory includes the private helper. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.ReeInnerCharacterStabilizerTransportR63.stabilizerEquiv, `Feit.ReeInnerCharacterStabilizerTransportR63.stabilizer_card] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeInnerCharacterStabilizerTransportR63
feit_assert_no_direct_conclusion_hypothesis Feit.ReeInnerCharacterStabilizerTransportR63.stabilizerEquiv
feit_report_type Feit.ReeInnerCharacterStabilizerTransportR63.stabilizerEquiv
#print Feit.ReeInnerCharacterStabilizerTransportR63.stabilizerEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.ReeInnerCharacterStabilizerTransportR63.stabilizer_card
feit_report_type Feit.ReeInnerCharacterStabilizerTransportR63.stabilizer_card
#print Feit.ReeInnerCharacterStabilizerTransportR63.stabilizer_card

/-! Structural stored-expression display adapted from the passed OrdinaryConclusion
audit. No whnf, delta reduction, new mathematical declaration or proof replay.
Every outer forall domain, any literal let value, and terminal result is displayed.
Both selections must retain N, a, phi and chi exactly once. -/
run_cmd do
  liftTermElabM do
    for target in #[`Feit.ReeInnerCharacterStabilizerTransportR63.stabilizerEquiv, `Feit.ReeInnerCharacterStabilizerTransportR63.stabilizer_card] do
      let info ← getConstInfo target
      let requiredContexts : Array Name := #[]
      let requiredInputs : Array Name := #[`N, `a, `phi, `chi]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
              if requiredInputs.contains n then
                logInfo m!"FEIT_STORED_CITED_INPUT {n}: {t}"
              let result ← visit fuel (body.instantiate1 x)
              return (result.1, result.2.push n)
          | .letE n t value body nondep =>
            logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
            withLetDecl n t value (nondep := nondep) fun x => do
              let result ← visit fuel (body.instantiate1 x)
              return (result.1.push n, result.2)
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
            return (#[], #[])
      let (foundContexts, foundInputs) ← visit 256 info.type
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one literal original context let {n}"
      for n in requiredInputs do
        unless (foundInputs.filter (· == n)).size == 1 do
          throwError "Expected exactly one SAME-character stabilizer input binder {n}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all four required SAME-character inputs present exactly once"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ReeInnerCharacterStabilizerTransportR63] do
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

