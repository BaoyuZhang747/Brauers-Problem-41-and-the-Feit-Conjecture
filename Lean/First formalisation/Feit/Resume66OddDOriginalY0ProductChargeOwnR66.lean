import Feit.AxiomGate
import Feit.OddDOriginalY0ProductChargeR66

/-! Strict audit of the SAME original y0 product/charge calculation.
All factor actions, exact duality and designated coordinate attachment remain visible.
No obstruction/charge/field outcome input; mandatory unfiltered stored-value inventory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY0ProductChargeR66.original_y0_product_charge] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY0ProductChargeR66
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0ProductChargeR66.original_y0_product_charge
feit_report_type Feit.OddDOriginalY0ProductChargeR66.original_y0_product_charge
#print Feit.OddDOriginalY0ProductChargeR66.original_y0_product_charge

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY0ProductChargeR66.original_y0_product_charge] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition do
        throwError "Expected proposition-valued theorem {declaration}"
      let required : Array Name := #[`H, `N, `zDual, `hzDual, `T, `R, `k, `Fq, `ell2, `x, `a, `r, `hkz, `hkT, `hkR, `hFqT, `hFqR, `chi, `z0, `omega, `pair, `n, `i, `hCoordZero, `hCoordOmega, `hDuality]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hkS, `hFqS, `hObstruction, `hCentral, `hPairZero, `hPairOmega,
                `hchargeZero, `hchargeOmega, `hfield, `hpacket, `hmatched].contains n then
              throwError "Unexpected supplied product/charge outcome {n}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_TELESCOPE_BINDER {n} : {t}"
              if required.contains n then
                logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
              let found ← visit fuel (body.instantiate1 x)
              return found.push n
          | .letE n _ _ _ _ =>
            throwError "Unexpected outer context let {n}"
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
            unless countConjuncts 6 e == 5 &&
                (Expr.find? (fun t => t.isConstOf
                  ``Feit.OrdinaryIrreducibleCharacter.centralCharacter) e).isSome do
              throwError "Expected five actual product/obstruction/charge conjuncts"
            return #[]
      let found ← visit 256 info.type
      for n in required do
        unless (found.filter (· == n)).size == 1 do
          throwError "Expected exactly one original input {n}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {declaration}: {found.size} forall binders; {required.size} original names; no outer context lets"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0ProductChargeR66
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
