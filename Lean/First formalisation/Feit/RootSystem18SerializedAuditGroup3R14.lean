import Feit.AxiomGate
import Feit.ImportedLinearAlgebraRootSystemWeylGroupR14
import Feit.ImportedRepresentationTheorySubmoduleR14
import Feit.ImportedLinearAlgebraRootSystemIrreducibleR14
import Feit.ImportedLinearAlgebraRootSystemFiniteLemmasR14
import Feit.ImportedOrderIntervalSetOrdConnectedLinearR14
import Feit.ImportedLinearAlgebraRootSystemChainR14
import Feit.ImportedLinearAlgebraRootSystemBaseR14

open Lean Elab Command
set_option pp.maxSteps 1000000

feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemWeylGroupR14
feit_assert_module_axioms Feit.ImportedRepresentationTheorySubmoduleR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemIrreducibleR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemFiniteLemmasR14
feit_assert_module_axioms Feit.ImportedOrderIntervalSetOrdConnectedLinearR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemChainR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemBaseR14

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedLinearAlgebraRootSystemWeylGroupR14, `Feit.ImportedRepresentationTheorySubmoduleR14, `Feit.ImportedLinearAlgebraRootSystemIrreducibleR14, `Feit.ImportedLinearAlgebraRootSystemFiniteLemmasR14, `Feit.ImportedOrderIntervalSetOrdConnectedLinearR14, `Feit.ImportedLinearAlgebraRootSystemChainR14, `Feit.ImportedLinearAlgebraRootSystemBaseR14] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing serialized module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing serialized module data {moduleName}"
    for declaration in moduleData.constNames do
      liftTermElabM do
        let info ← getConstInfo declaration
        withOptions (fun options => (options.setBool `pp.explicit true).setBool `pp.universes true) do
          logInfo m!"FEIT_SERIALIZED_TYPE {moduleName} {declaration}: {info.type}"
