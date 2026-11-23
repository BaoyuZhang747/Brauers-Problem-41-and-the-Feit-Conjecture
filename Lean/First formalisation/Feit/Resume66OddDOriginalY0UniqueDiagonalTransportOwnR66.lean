import Feit.AxiomGate
import Feit.OddDOriginalY0UniqueDiagonalTransportR66

/-! Strict first audit of the original y=0 unique actual diagonal transport.
One public Prop endpoint; every original/geometric domain and complete
existential result is printed. All generated module values remain mandatory;
no generated-value or instance exemption is introduced. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY0UniqueDiagonalTransportR66.original_y0_unique_diagonal_transport] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY0UniqueDiagonalTransportR66
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0UniqueDiagonalTransportR66.original_y0_unique_diagonal_transport
feit_report_type Feit.OddDOriginalY0UniqueDiagonalTransportR66.original_y0_unique_diagonal_transport
#print Feit.OddDOriginalY0UniqueDiagonalTransportR66.original_y0_unique_diagonal_transport

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY0UniqueDiagonalTransportR66.original_y0_unique_diagonal_transport] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition do
        throwError "Expected proposition-valued theorem {declaration}"
      let required : Array Name := #[`G, `rho, `O, `r, `hr, `s, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `D1, `D2, `DA, `OG, `OH, `O1, `O2, `g, `h, `c1, `c2, `num, `den, `a, `hCusp1, `hCusp2, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `N, `hUN, `A, `OL, `JL, `ZD, `D, `k, `gComp, `graph, `dual, `oddC, `cusp, `staircase, `hcoordinates, `hk, `hgComp, `hcusp, `hstaircase, `iota, `F, `sDual, `lineEquiv, `scalar, `representative, `character, `hfixed, `hrepresentative, `hconjugation, `hcentral, `hclass, `hscalarNormalForm, `hscalar, `hRho, `H0, `TGeom, `j, `FH0, `FTGeom, `z, `omega, `hz, `hzz, `hw, `hwz, `hwords, `hHz, `hHw, `hTz, `hTw, `hLangH, `hLangT, `model, `T0, `hN, `hT0]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hcoeff, `hcard, `hpacket4, `hnorm, `hline, `hmultiplicity,
                `q, `hq, `hker, `hpacket, `hfibre, `heval, `hbij, `hcover, `hregular,
                `xi, `c, `e, `hfix, `hinner, `hcommon, `hinc, `hlineRho, `hbase, `hxiline,
                `htransport, `hunique, `honto, `hqonto].contains n then
              throwError "Unexpected supplied quotient/packet outcome {n}"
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
            unless e.getAppFn'.isConstOf ``Exists do
              throwError "Expected internally chosen common class and unique transport conclusion"
            return #[]
      let found ← visit 256 info.type
      for n in required do
        unless (found.filter (· == n)).size == 1 do
          throwError "Expected exactly one original input {n}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {declaration}: {found.size} forall binders; {required.size} original names; no outer context lets"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0UniqueDiagonalTransportR66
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
