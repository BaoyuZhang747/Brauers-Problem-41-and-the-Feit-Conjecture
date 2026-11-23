import Feit.AxiomGate
import Feit.ImportedAlgebraGroupSubgroupEvenR14
import Feit.ImportedAlgebraRingSumsOfSquaresR14
import Feit.ImportedLinearAlgebraRootSystemIsValuedInR14
import Feit.ImportedLinearAlgebraRootSystemRootPositiveR14
import Feit.ImportedLinearAlgebraRootSystemFiniteCanonicalBilinearR14
import Feit.ImportedLinearAlgebraRootSystemReducedR14
import Feit.ImportedLinearAlgebraBilinearFormOrthogonalR14
import Feit.ImportedLinearAlgebraRootSystemBaseChangeR14
import Feit.ImportedLinearAlgebraRootSystemFiniteNondegenerateR14
import Feit.ImportedLinearAlgebraRootSystemBasicR14
import Feit.ImportedLinearAlgebraRootSystemHomR14
import Feit.ImportedLinearAlgebraRootSystemWeylGroupR14
import Feit.ImportedRepresentationTheorySubmoduleR14
import Feit.ImportedLinearAlgebraRootSystemIrreducibleR14
import Feit.ImportedLinearAlgebraRootSystemFiniteLemmasR14
import Feit.ImportedOrderIntervalSetOrdConnectedLinearR14
import Feit.ImportedLinearAlgebraRootSystemChainR14
import Feit.ImportedLinearAlgebraRootSystemBaseR14

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedAlgebraGroupSubgroupEvenR14, `Feit.ImportedAlgebraRingSumsOfSquaresR14, `Feit.ImportedLinearAlgebraRootSystemIsValuedInR14, `Feit.ImportedLinearAlgebraRootSystemRootPositiveR14, `Feit.ImportedLinearAlgebraRootSystemFiniteCanonicalBilinearR14, `Feit.ImportedLinearAlgebraRootSystemReducedR14, `Feit.ImportedLinearAlgebraBilinearFormOrthogonalR14, `Feit.ImportedLinearAlgebraRootSystemBaseChangeR14, `Feit.ImportedLinearAlgebraRootSystemFiniteNondegenerateR14, `Feit.ImportedLinearAlgebraRootSystemBasicR14, `Feit.ImportedLinearAlgebraRootSystemHomR14, `Feit.ImportedLinearAlgebraRootSystemWeylGroupR14, `Feit.ImportedRepresentationTheorySubmoduleR14, `Feit.ImportedLinearAlgebraRootSystemIrreducibleR14, `Feit.ImportedLinearAlgebraRootSystemFiniteLemmasR14, `Feit.ImportedOrderIntervalSetOrdConnectedLinearR14, `Feit.ImportedLinearAlgebraRootSystemChainR14, `Feit.ImportedLinearAlgebraRootSystemBaseR14] do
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
