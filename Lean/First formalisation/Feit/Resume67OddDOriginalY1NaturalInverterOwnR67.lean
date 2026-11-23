import Feit.AxiomGate
import Feit.OddDOriginalY1NaturalInverterR67

/-! Strict audit of the SAME natural-basis y1 inverter. Every selected and
module type/value is checked for placeholders, metavariables and free variables.
The actual F/sDual existential result and six nonreducing constructed contexts
are checked; all private/generated values remain mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1NaturalInverterR67.Index,
      `Feit.OddDOriginalY1NaturalInverterR67.original_y1_natural_rational_inverter] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalY1NaturalInverterR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1NaturalInverterR67.original_y1_natural_rational_inverter
feit_report_type Feit.OddDOriginalY1NaturalInverterR67.original_y1_natural_rational_inverter
#print Feit.OddDOriginalY1NaturalInverterR67.original_y1_natural_rational_inverter
feit_report_type Feit.OddDOriginalY1NaturalInverterR67.Index
#print Feit.OddDOriginalY1NaturalInverterR67.Index

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalY1NaturalInverterR67.original_y1_natural_rational_inverter
    let info ← getConstInfo declaration
    unless ← isProp info.type do throwError "Expected inverter theorem"
    let required : Array Name := #[`K, `p, `f, `ζ, `hζ, `hq, `s, `c, `first, `hc, `V, `B, `Q, `hQ, `hPermQ, `SO, `hSO, `reflection, `hReflection, `A, `iota, `hIota, `hSquare, `hAnti, `H, `cliff, `hCliff, `zDual, `hScalar, `natCover, `hNatural, `hEvenWord, `b, `T, `bPrime, `R, `hB, `hT, `hPrime, `hFactor, `FqSpin, `Phi, `hPhiScalar, `hPhiBasis, `hCliffF, `σ, `hσ, `σV, `hσB, `FqNat, `hFqNat, `hCoverF, `tNat, `hS, `hSPlus, `hSMinus, `hSE, `hSJ, `D, `pi, `hPiMinus, `sDual, `hParameter, `x, `tau, `hCuspidal, `hcase, `F0Nat, `FNat, `F, `hF0, `hF, `hFDual]
    let contexts : Array Name := #[`P, `W, `k, `h, `g, `r]
    let rec visit (fuel : Nat) (e : Expr) (ff ss dd : Option Expr) :
        MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original telescope exceeds192 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hk2, `hkg, `hg2, `hF0h, `hF0g, `hFqh, `hFqg,
              `hkr, `hrg, `hinverts, `hgcentral, `hcentral, `hcomponentR,
              `hcomponentGR, `hW, `hNatPrime, `hInverter, `hRational,
              `hFixed, `hResult, `hfield, `hmatched].contains n then
            throwError "Unexpected supplied representative/inverter outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_TELESCOPE_BINDER {n}: {t}"
            if required.contains n then logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
            let found ← visit fuel (body.instantiate1 x)
              (if n == `F then some x else ff)
              (if n == `sDual then some x else ss)
              (if n == `D then some x else dd)
            return (found.1.push n, found.2)
        | .letE n t v body _ =>
          unless contexts.contains n do throwError "Unexpected original context {n}"
          logInfo m!"FEIT_TELESCOPE_LET {n}: {t} := {v}"
          withLetDecl n t v fun x => do
            let found ← visit fuel (body.instantiate1 x) ff ss dd
            return (found.1, found.2.push n)
        | .mdata _ body => visit fuel body ff ss dd
        | _ =>
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
          let some actualF := ff | throwError "Missing actual F"
          let some actualS := ss | throwError "Missing actual sDual"
          let some actualD := dd | throwError "Missing actual D"
          unless e.getAppFn'.isConstOf ``Exists do throwError "Expected existential inverter"
          let args := e.getAppArgs
          unless args.size == 2 do throwError "Unexpected existential application"
          unless ← isDefEq args[0]! actualD do throwError "Inverter carrier differs from SAME D"
          let .lam _ _ body _ := args[1]! | throwError "Expected literal inverter predicate"
          withLocalDeclD `inverter actualD fun u => do
            let appliedF ← mkAppM ``DFunLike.coe #[actualF, u]
            let fixed ← mkEq appliedF u
            let invU ← mkAppM ``Inv.inv #[u]
            let invS ← mkAppM ``Inv.inv #[actualS]
            let us ← mkAppM ``HMul.hMul #[u, actualS]
            let conj ← mkAppM ``HMul.hMul #[us, invU]
            let inverse ← mkEq conj invS
            let target ← mkAppM ``And #[fixed, inverse]
            unless ← isDefEq (body.instantiate1 u) target do
              throwError "Result is not SAME F-fixed inverter of SAME sDual"
            logInfo m!"FEIT_SAME_PARAMETER_RESULT_PASS {target}"
          return (#[], #[])
    let found ← visit 192 info.type none none none
    for n in required do
      unless (found.1.filter (· == n)).size == 1 do
        throwError "Expected exactly one original input {n}"
    for n in contexts do
      unless (found.2.filter (· == n)).size == 1 do
        throwError "Expected exactly one constructed context {n}"
    unless found.1.size == 81 && found.2.size == 6 do
      throwError "Expected81 actual domains and6 constructed contexts"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {found.1.size} domains; {required.size} names; {found.2.size} contexts"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1NaturalInverterR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    else
      throwError "Unexpected valueless inventory declaration {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
