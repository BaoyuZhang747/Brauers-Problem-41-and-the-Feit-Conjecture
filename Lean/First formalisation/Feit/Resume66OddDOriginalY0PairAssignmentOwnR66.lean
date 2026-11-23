import Feit.AxiomGate
import Feit.OddDOriginalY0PairAssignmentR66

/-! Strict audit of the actual pair assignment: one data export and two
proposition exports, every input domain and result, and all private/generated
stored values without exemptions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY0PairAssignmentR66.packetConjugate,
      `Feit.OddDOriginalY0PairAssignmentR66.projector_conjugate_finrank,
      `Feit.OddDOriginalY0PairAssignmentR66.original_y0_pair_assignment] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY0PairAssignmentR66
-- packetConjugate is data-valued Packet→Packet; xi is its legitimate input.
-- Proposition-only direct-conclusion controls below apply to both theorems.
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0PairAssignmentR66.projector_conjugate_finrank
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0PairAssignmentR66.original_y0_pair_assignment
feit_report_type Feit.OddDOriginalY0PairAssignmentR66.packetConjugate
feit_report_type Feit.OddDOriginalY0PairAssignmentR66.projector_conjugate_finrank
feit_report_type Feit.OddDOriginalY0PairAssignmentR66.original_y0_pair_assignment
#print Feit.OddDOriginalY0PairAssignmentR66.packetConjugate
#print Feit.OddDOriginalY0PairAssignmentR66.projector_conjugate_finrank
#print Feit.OddDOriginalY0PairAssignmentR66.original_y0_pair_assignment

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY0PairAssignmentR66.packetConjugate,
      `Feit.OddDOriginalY0PairAssignmentR66.projector_conjugate_finrank,
      `Feit.OddDOriginalY0PairAssignmentR66.original_y0_pair_assignment] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      let expected : Bool := declaration != `Feit.OddDOriginalY0PairAssignmentR66.packetConjugate
      unless proposition == expected do
        throwError "Unexpected proposition/data kind for {declaration}"
      let required : Array Name :=
        if declaration == `Feit.OddDOriginalY0PairAssignmentR66.packetConjugate then
          #[`G, `N, `rho, `xi, `g]
        else if declaration == `Feit.OddDOriginalY0PairAssignmentR66.projector_conjugate_finrank then
          #[`A, `chi, `U, `theta, `a]
        else #[`G, `rho, `O, `r, `hr, `s, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `D1, `D2, `DA, `OG, `OH, `O1, `O2, `g, `h, `c1, `c2, `num, `den, `a, `hCusp1, `hCusp2, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `N, `hUN]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hcoeff, `hcard, `hpacket4, `hnorm, `hline, `hmultiplicity,
                `hcover, `hassignment, `hsurj].contains n then
              throwError "Unexpected supplied outcome {n}"
            if declaration == `Feit.OddDOriginalY0PairAssignmentR66.original_y0_pair_assignment &&
                #[`xi, `hpositive, `hpair, `hunique].contains n then
              throwError "Original chosen constituent/incidence must be derived: {n}"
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
            return #[]
      let found ← visit 256 info.type
      for n in required do
        unless (found.filter (· == n)).size == 1 do
          throwError "Expected exactly one original input {n}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {declaration}: {found.size} forall binders; {required.size} original names; no outer context lets"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0PairAssignmentR66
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
