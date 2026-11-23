import Feit.AxiomGate
import Feit.OddDOriginalY0ReflectionFactorActionsR66

/-! Strict audit of the SAME two-vector Spin lift and positive Frobenius.
Primitive unit squares, orthogonality and literal T/R expressions stay visible.
Component actions/fixed-b/commutation are derived; all private/generated values mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY0ReflectionFactorActionsR66.original_reflection_factor_actions] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY0ReflectionFactorActionsR66
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0ReflectionFactorActionsR66.original_reflection_factor_actions
feit_report_type Feit.OddDOriginalY0ReflectionFactorActionsR66.original_reflection_factor_actions
#print Feit.OddDOriginalY0ReflectionFactorActionsR66.original_reflection_factor_actions

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY0ReflectionFactorActionsR66.original_reflection_factor_actions] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition do
        throwError "Expected proposition-valued theorem {declaration}"
      let required : Array Name := #[`K, `p, `f, `ζ, `hζ, `hq, `A, `H, `cliff, `hCliff, `zDual, `hScalar, `s, `b, `uPlus, `u0, `hB, `hPlusSquare, `hZeroSquare, `hPlusZero, `Fq, `Phi, `hIntertwine, `hCoefficients, `hFPlus, `hFFirst, `tail, `T, `hT, `hPlusTail, `hZeroTail, `hFTail, `c, `E, `J, `R, `hFactor, `hPlusE, `hZeroE, `hPlusJ, `hZeroJ, `hFE, `hFJ]
      let requiredContexts : Array Name := #[`a, `k, `r, `F0]
      let expectedForalls : Nat := 48
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hKFirst, `hKTail, `hKE, `hKJ, `hComponent, `hkz, `hkT, `hkR, `hFqT, `hFqR, `hFqB, `hFqK, `hF0K, `hF0Compatibility, `hCommuteFq, `hScalarFactorsCharge, `hFixCharge, `hTCharge, `hFactorsCharge, `hScalarTCharge, `hFqS, `hObstruction, `hchargeZero, `hchargeOmega, `hfield, `hpacket, `hmatched].contains n then
              throwError "Unexpected supplied factor/sign/charge outcome {n}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_TELESCOPE_BINDER {n} : {t}"
              if required.contains n then
                logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
              let found ← visit fuel (body.instantiate1 x)
              return (found.1, found.2.push n)
          | .letE n t value body nondep =>
            unless requiredContexts.contains n do
              throwError "Unexpected outer context let {n}"
            logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
            withLetDecl n t value (nondep := nondep) fun x => do
              let found ← visit fuel (body.instantiate1 x)
              return (found.1.push n, found.2)
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
            let rec countConjuncts (fuel : Nat) (t : Expr) : Nat :=
              match fuel with
              | 0 => 0
              | fuel + 1 =>
                if t.getAppFn'.isConstOf ``And && t.getAppNumArgs == 2 then
                  1 + countConjuncts fuel (t.getAppArgs[1]!)
                else 1
            unless countConjuncts 8 e == 7 do
              throwError "Expected seven same-reflection/Frobenius conclusions"
            return (#[], #[])
      let (foundContexts, foundInputs) ← visit 256 info.type
      for n in required do
        unless (foundInputs.filter (· == n)).size == 1 do
          throwError "Expected exactly one original input {n}"
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one constructed context {n}"
      unless foundInputs.size == expectedForalls && foundContexts.size == 4 do
        throwError "Unexpected stored theorem telescope sizes"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {declaration}: {foundInputs.size} forall binders; {required.size} original names; {foundContexts.size} literal context lets"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0ReflectionFactorActionsR66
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
