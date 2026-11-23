import Feit.AxiomGate
import Feit.E6CharacteristicTwoTorusCardR66

/-! First strict audit of the original inverse-square fixed-torus cardinality in characteristic-two E6.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6CharacteristicTwoTorusCardR66.original_torus_card] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6CharacteristicTwoTorusCardR66
feit_assert_no_direct_conclusion_hypothesis Feit.E6CharacteristicTwoTorusCardR66.original_torus_card
feit_report_type Feit.E6CharacteristicTwoTorusCardR66.original_torus_card
#print Feit.E6CharacteristicTwoTorusCardR66.original_torus_card

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
        `Feit.E6CharacteristicTwoTorusCardR66.original_torus_card] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition do
        throwError "Expected proposition-valued original fixed-torus cardinality theorem"
      let required : Array Name := #[`k, `G, `Tminus, `psi, `eT, `hInverseSquare]
      let contexts : Array Name := #[]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hCard, `hTcard, `hGenerator, `hOrder, `hEquivFixed,
                `hFixedCard, `hRootsCard, `hMatched].contains n then
              throwError "Unexpected supplied fixed-torus cardinality/generator outcome {n}"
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
            unless e.getAppFn'.isConstOf ``Eq && e.getAppNumArgs == 3 do
              throwError "Expected an equality for the literal fixed-torus cardinality"
            let lhs := e.getAppArgs[1]!
            let rhs := e.getAppArgs[2]!
            unless lhs.getAppFn'.isConstOf ``Nat.card && lhs.getAppNumArgs == 1 &&
                rhs == mkNatLit 3 do
              throwError "Expected Nat.card of the actual fixed carrier equal to three"
            logInfo m!"FEIT_FIXED_TORUS_CARRIER {lhs.getAppArgs[0]!}"
            logInfo m!"FEIT_RESULT_SHAPE {declaration} literal_cardinality_three=true"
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
  for moduleName in #[`Feit.E6CharacteristicTwoTorusCardR66] do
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

