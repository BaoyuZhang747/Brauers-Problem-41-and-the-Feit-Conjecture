import Feit.AxiomGate
import Feit.ImportedAlgebraGroupSubgroupEvenR14
import Feit.ImportedAlgebraRingSumsOfSquaresR14
import Feit.ImportedLinearAlgebraRootSystemIsValuedInR14
import Feit.ImportedLinearAlgebraRootSystemRootPositiveR14
import Feit.ImportedLinearAlgebraRootSystemFiniteCanonicalBilinearR14
import Feit.ImportedLinearAlgebraRootSystemReducedR14

open Lean Elab Command
set_option pp.maxSteps 1000000

feit_assert_module_axioms Feit.ImportedAlgebraGroupSubgroupEvenR14
feit_assert_module_axioms Feit.ImportedAlgebraRingSumsOfSquaresR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemIsValuedInR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemRootPositiveR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemFiniteCanonicalBilinearR14
feit_assert_module_axioms Feit.ImportedLinearAlgebraRootSystemReducedR14

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedAlgebraGroupSubgroupEvenR14, `Feit.ImportedAlgebraRingSumsOfSquaresR14, `Feit.ImportedLinearAlgebraRootSystemIsValuedInR14, `Feit.ImportedLinearAlgebraRootSystemRootPositiveR14, `Feit.ImportedLinearAlgebraRootSystemFiniteCanonicalBilinearR14, `Feit.ImportedLinearAlgebraRootSystemReducedR14] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing serialized module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing serialized module data {moduleName}"
    for declaration in moduleData.constNames do
      liftTermElabM do
        let info ← getConstInfo declaration
        withOptions (fun options => (options.setBool `pp.explicit true).setBool `pp.universes true) do
          logInfo m!"FEIT_SERIALIZED_TYPE {moduleName} {declaration}: {info.type}"
