import Feit.AxiomGate
import Feit.E6PreConjugationPositiveDomainR66

/-! First strict audit of the original pre-conjugation positive square-domain attachment in characteristic-two E6.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6PreConjugationPositiveDomainR66.original_positive_domain] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6PreConjugationPositiveDomainR66
feit_assert_no_direct_conclusion_hypothesis Feit.E6PreConjugationPositiveDomainR66.original_positive_domain
feit_report_type Feit.E6PreConjugationPositiveDomainR66.original_positive_domain
#print Feit.E6PreConjugationPositiveDomainR66.original_positive_domain

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
        `Feit.E6PreConjugationPositiveDomainR66.original_positive_domain] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition do
        throwError "Expected proposition-valued original positive-domain theorem"
      let required : Array Name := #[`k, `G, `BG, `iBG, `phi, `n, `hn, `hFn,
        `FBG, `psiBG, `hF, `hPsi, `K, `hPrime, `f, `hf]
      let contexts : Array Name := #[]
      let rec shape (fuel : Nat) (e : Expr) : Nat × Nat :=
        match fuel with
        | 0 => (0, 0)
        | fuel + 1 =>
          if e.getAppFn'.isConstOf ``Exists && e.getAppNumArgs == 2 then
            match e.getAppArgs[1]! with
            | .lam _ _ body _ =>
              let result := shape fuel body
              (result.1 + 1, result.2)
            | _ => (0, 0)
          else if e.getAppFn'.isConstOf ``And && e.getAppNumArgs == 2 then
            let result := shape fuel (e.getAppArgs[1]!)
            (result.1, result.2 + 1)
          else (0, 1)
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hAmbient, `hRestricted, `hBDomain, `hBpower, `hLangB,
                `hRoot, `hTwo, `hMatched].contains n then
              throwError "Unexpected supplied target square/domain/iterate outcome {n}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_TELESCOPE_BINDER {n} : {t}"
              if required.contains n then
                logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
              let result ← visit fuel (body.instantiate1 x)
              return (result.1, result.2.push n)
          | .letE n t value body nondep =>
            unless contexts.contains n do
              throwError "Unexpected stored outer context let {n}"
            logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
            withLetDecl n t value (nondep := nondep) fun x => do
              let result ← visit fuel (body.instantiate1 x)
              return (result.1.push n, result.2)
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
            let resultShape := shape 64 e
            unless resultShape == (0, 4) do
              throwError "Expected no existential witnesses and four conjuncts, found {resultShape}"
            let clauses := #[e.getAppArgs[0]!, e.getAppArgs[1]!.getAppArgs[0]!,
              e.getAppArgs[1]!.getAppArgs[1]!.getAppArgs[0]!,
              e.getAppArgs[1]!.getAppArgs[1]!.getAppArgs[1]!]
            unless clauses[0]!.getAppFn'.isConstOf ``Eq &&
                clauses[1]!.getAppFn'.isConstOf ``Eq &&
                clauses[2]!.getAppFn'.isConstOf ``Feit.FiniteModelSteinbergR11.Domain &&
                clauses[3]!.getAppFn'.isConstOf ``Eq do
              throwError "Expected ambient square, restricted square, positive Domain, iterate square"
            logInfo m!"FEIT_RESULT_SHAPE {declaration} exists={resultShape.1} conjuncts={resultShape.2}"
            return (#[], #[])
      let (foundContexts, foundInputs) ← visit 256 info.type
      for n in required do
        unless (foundInputs.filter (· == n)).size == 1 do
          throwError "Expected exactly one original input {n}"
      for n in contexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one same-Lang context let {n}"
      unless foundContexts.size == contexts.size do
        throwError "Unexpected outer context count"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {declaration}: {foundInputs.size} forall binders; {required.size} required names; {foundContexts.size} context lets"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6PreConjugationPositiveDomainR66] do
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

