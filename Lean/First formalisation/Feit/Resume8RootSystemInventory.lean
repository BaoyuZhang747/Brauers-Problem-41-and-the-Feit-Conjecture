import Feit.AxiomGate
import Feit.ImportedAlgebraPolynomialSequenceR8
import Feit.ImportedLinearAlgebraFiniteSpanR8
import Feit.ImportedRingTheoryPolynomialChebyshevR8
import Feit.ImportedLinearAlgebraReflectionR8
import Feit.ImportedLinearAlgebraRootSystemDefsR8

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedAlgebraPolynomialSequenceR8, `Feit.ImportedLinearAlgebraFiniteSpanR8, `Feit.ImportedRingTheoryPolynomialChebyshevR8, `Feit.ImportedLinearAlgebraReflectionR8, `Feit.ImportedLinearAlgebraRootSystemDefsR8] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
