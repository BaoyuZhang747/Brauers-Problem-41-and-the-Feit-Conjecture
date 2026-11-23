import Feit.AxiomGate
import Feit.E8A4PairCentralIsogenyStatementR57

/-! First new-only audit of ten concrete carrier/source definitions and two structure types; no inhabitant or classification theorem is asserted.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8A4PairCentralIsogenyStatementR57.specialFive,
      `Feit.E8A4PairCentralIsogenyStatementR57.specialPair,
      `Feit.E8A4PairCentralIsogenyStatementR57.matrixPoint,
      `Feit.E8A4PairCentralIsogenyStatementR57.DiagonalPair,
      `Feit.E8A4PairCentralIsogenyStatementR57.pairEvaluation,
      `Feit.E8A4PairCentralIsogenyStatementR57.IsDiagonalPoint,
      `Feit.E8A4PairCentralIsogenyStatementR57.TorusSquare,
      `Feit.E8A4PairCentralIsogenyStatementR57.KernelAnnihilator,
      `Feit.E8A4PairCentralIsogenyStatementR57.CentralKernel,
      `Feit.E8A4PairCentralIsogenyStatementR57.OriginalPairIsogenyStatement] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4PairCentralIsogenyStatementR57
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.specialFive
#print Feit.E8A4PairCentralIsogenyStatementR57.specialFive
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.specialPair
#print Feit.E8A4PairCentralIsogenyStatementR57.specialPair
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.matrixPoint
#print Feit.E8A4PairCentralIsogenyStatementR57.matrixPoint
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.DiagonalPair
#print Feit.E8A4PairCentralIsogenyStatementR57.DiagonalPair
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.pairEvaluation
#print Feit.E8A4PairCentralIsogenyStatementR57.pairEvaluation
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.IsDiagonalPoint
#print Feit.E8A4PairCentralIsogenyStatementR57.IsDiagonalPoint
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.TorusSquare
#print Feit.E8A4PairCentralIsogenyStatementR57.TorusSquare
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.KernelAnnihilator
#print Feit.E8A4PairCentralIsogenyStatementR57.KernelAnnihilator
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.CentralKernel
#print Feit.E8A4PairCentralIsogenyStatementR57.CentralKernel
feit_report_type Feit.E8A4PairCentralIsogenyStatementR57.OriginalPairIsogenyStatement
#print Feit.E8A4PairCentralIsogenyStatementR57.OriginalPairIsogenyStatement

-- These structures have types and constructors, not selected theorem values.
#print Feit.E8A4PairCentralIsogenyStatementR57.TorusCoordinates
#print Feit.E8A4PairCentralIsogenyStatementR57.Target

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.E8A4PairCentralIsogenyStatementR57.specialFive,
      `Feit.E8A4PairCentralIsogenyStatementR57.specialPair,
      `Feit.E8A4PairCentralIsogenyStatementR57.matrixPoint,
      `Feit.E8A4PairCentralIsogenyStatementR57.DiagonalPair,
      `Feit.E8A4PairCentralIsogenyStatementR57.pairEvaluation,
      `Feit.E8A4PairCentralIsogenyStatementR57.IsDiagonalPoint,
      `Feit.E8A4PairCentralIsogenyStatementR57.TorusSquare,
      `Feit.E8A4PairCentralIsogenyStatementR57.KernelAnnihilator,
      `Feit.E8A4PairCentralIsogenyStatementR57.CentralKernel,
      `Feit.E8A4PairCentralIsogenyStatementR57.OriginalPairIsogenyStatement] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4PairCentralIsogenyStatementR57] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"

