import Feit.AxiomGate
import Feit.ImportedAlgebraPolynomialSequenceR8
import Feit.ImportedLinearAlgebraFiniteSpanR8
import Feit.ImportedRingTheoryPolynomialChebyshevR8
import Feit.ImportedLinearAlgebraReflectionR8
import Feit.ImportedLinearAlgebraRootSystemDefsR8

open Lean Elab Command
set_option pp.maxSteps 1000000

feit_assert_module_axioms Feit.ImportedAlgebraPolynomialSequenceR8
feit_assert_module_axioms Feit.ImportedLinearAlgebraFiniteSpanR8
feit_assert_module_axioms Feit.ImportedRingTheoryPolynomialChebyshevR8
feit_assert_module_axioms Feit.ImportedLinearAlgebraReflectionR8
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemDefsR8

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedAlgebraPolynomialSequenceR8, `Feit.ImportedLinearAlgebraFiniteSpanR8, `Feit.ImportedRingTheoryPolynomialChebyshevR8, `Feit.ImportedLinearAlgebraReflectionR8, `Feit.ImportedLinearAlgebraRootSystemDefsR8] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing serialized module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing serialized module data {moduleName}"
    for declaration in moduleData.constNames do
      liftTermElabM do
        let info ← getConstInfo declaration
        withOptions (fun options => (options.setBool `pp.explicit true).setBool `pp.universes true) do
          logInfo m!"FEIT_SERIALIZED_TYPE {moduleName} {declaration}: {info.type}"
