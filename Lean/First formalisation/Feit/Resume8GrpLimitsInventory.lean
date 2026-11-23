import Feit.AxiomGate
import Feit.ImportedAlgebraCategoryMonCatShrinkR8
import Feit.ImportedAlgebraCategoryGrpShrinkR8
import Feit.ImportedCategoryTheoryMonoidalBraidedOppositeR8
import Feit.ImportedCategoryTheoryMonoidalComon_R8
import Feit.ImportedCategoryTheoryMonoidalCartesianShrinkYonedaR8
import Feit.ImportedCategoryTheoryMonoidalInternalLimitsR8
import Feit.ImportedCategoryTheoryMonoidalCartesianGrpLimitsR8

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedAlgebraCategoryMonCatShrinkR8, `Feit.ImportedAlgebraCategoryGrpShrinkR8, `Feit.ImportedCategoryTheoryMonoidalBraidedOppositeR8, `Feit.ImportedCategoryTheoryMonoidalComon_R8, `Feit.ImportedCategoryTheoryMonoidalCartesianShrinkYonedaR8, `Feit.ImportedCategoryTheoryMonoidalInternalLimitsR8, `Feit.ImportedCategoryTheoryMonoidalCartesianGrpLimitsR8] do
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
