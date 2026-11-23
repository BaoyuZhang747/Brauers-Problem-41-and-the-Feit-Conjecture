import Feit.AxiomGate
import Feit.ImportedLinearAlgebraBilinearFormOrthogonalR14
import Feit.ImportedLinearAlgebraRootSystemBaseChangeR14
import Feit.ImportedLinearAlgebraRootSystemFiniteNondegenerateR14
import Feit.ImportedLinearAlgebraRootSystemBasicR14
import Feit.ImportedLinearAlgebraRootSystemHomR14

open Lean Elab Command
set_option pp.maxSteps 1000000

feit_assert_module_axioms Feit.ImportedLinearAlgebraBilinearFormOrthogonalR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemBaseChangeR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemFiniteNondegenerateR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemBasicR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemHomR14

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedLinearAlgebraBilinearFormOrthogonalR14, `Feit.ImportedLinearAlgebraRootSystemBaseChangeR14, `Feit.ImportedLinearAlgebraRootSystemFiniteNondegenerateR14, `Feit.ImportedLinearAlgebraRootSystemBasicR14, `Feit.ImportedLinearAlgebraRootSystemHomR14] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing serialized module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing serialized module data {moduleName}"
    for declaration in moduleData.constNames do
      liftTermElabM do
        let info ← getConstInfo declaration
        withOptions (fun options => (options.setBool `pp.explicit true).setBool `pp.universes true) do
          logInfo m!"FEIT_SERIALIZED_TYPE {moduleName} {declaration}: {info.type}"
