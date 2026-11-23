import Feit.AxiomGate
import Feit.TrialityOriginalLowerForwardR66

/-! Fresh strict audit of the SAME original-data lower forward tuple.
Two public equalities; every stored domain/context/result is displayed.
Original raw coordinates and the retained whole-diagonal application are required.
All private/generated/instance values remain mandatory, without filtering. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple, `Feit.TrialityOriginalLowerForwardR66.lower_upper_square] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalLowerForwardR66
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple
feit_report_type Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple
#print Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalLowerForwardR66.lower_upper_square
feit_report_type Feit.TrialityOriginalLowerForwardR66.lower_upper_square
#print Feit.TrialityOriginalLowerForwardR66.lower_upper_square

/-! Structural stored-expression display adapted from the passed OrdinaryConclusion
audit. No whnf, delta reduction, new mathematical declaration or proof replay.
Every outer forall domain, any literal let value, and terminal result is displayed.
Each selection must retain its exact prescribed structural/published inputs once. -/
run_cmd do
  liftTermElabM do
    for target in #[`Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple, `Feit.TrialityOriginalLowerForwardR66.lower_upper_square] do
      let info ← getConstInfo target
      unless ← isProp info.type do
        throwError "Selected lower-forward result must be a proposition: {target}"
      let requiredContexts : Array Name := #[]
      let requiredInputs : Array Name :=
        #[`K, `k, `G, `L, `i, `sigma, `F, `FL, `tauL, `hFL, `y0, `m, `hroot, `hDomainG, `H, `theta, `d, `hrestrict, `l]
      let expectedForalls : Nat := 26
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hLower0, `hLower1, `hUpper0trace, `hUpper1trace,
                `hTrace0, `hTrace1, `hRadical, `hTuple, `hPoint, `hUpper,
                `hAction, `hMatched].contains n then
              throwError "Unexpected supplied lower-forward/trace target outcome: {n}"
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
            unless e.getAppFn'.isConstOf `Eq && e.getAppArgs.size == 3 do
              throwError "Unexpected terminal lower-forward result shape: {target}"
            logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
            return (#[], #[])
      let (foundContexts, foundInputs) ← visit 256 info.type
      unless foundInputs.size == expectedForalls do
        throwError "Unexpected complete forall count for {target}: {foundInputs.size}, expected {expectedForalls}"
      unless foundContexts.size == requiredContexts.size do
        throwError "Unexpected complete literal context count for {target}: {foundContexts.size}"
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one literal original context let {n}"
      for n in requiredInputs do
        unless (foundInputs.filter (· == n)).size == 1 do
          throwError "Expected exactly one required original lower-forward input binder {n}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all {requiredInputs.size} required original lower-forward inputs present exactly once"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalLowerForwardR66] do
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


/-! These are raw constant-occurrence checks, not reduction or proof replay.
They are necessary representation guards only; the actual stored type/body and
precise original object/source interpretation still require independent review. -/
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
            throwError "Raw stored-expression constant scan exceeded 65536 distinct structural nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ =>
            if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj _ _ body => pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    for target in #[`Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple, `Feit.TrialityOriginalLowerForwardR66.lower_upper_square] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing selected stored value {target}"
      let typeConstants ← constants s!"{target}:TYPE" info.type
      let valueConstants ← constants s!"{target}:VALUE" value
      let requiredType : Array Name :=
        if target == `Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple then
          #[`Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv,
            `Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv,
            `Feit.HomogeneousQuotientFiniteProductR8.inclusion,
            `Feit.HomogeneousSkewLangTranslationR8.pointTuple]
        else
          #[`Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv,
            `Feit.TrialityOriginalRawCoordinatesR66.rawUpperEquiv,
            `Feit.HomogeneousQuotientFiniteProductR8.inclusion]
      let requiredValue : Array Name :=
        if target == `Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple then
          #[`Feit.SkewEndomorphismNaturalityR8.diagonal_natural,
            `Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv]
        else
          #[`Feit.TrialityOriginalLowerForwardR66.lower_inclusion_tuple,
            `Feit.TrialityOriginalGeometricCoordinatesR58.lower_val]
      for n in requiredType do
        unless typeConstants.contains n do
          throwError "Selected stored type lacks required original-domain constant {target}: {n}"
      for n in requiredValue do
        unless valueConstants.contains n do
          throwError "Selected stored value lacks required retained application {target}: {n}"
      logInfo m!"FEIT_DERIVED_LOWER_FORWARD_VALUE_PASS {target}: requiredType={requiredType}; requiredValue={requiredValue}"
