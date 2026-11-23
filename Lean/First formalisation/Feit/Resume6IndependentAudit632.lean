import Feit.AxiomGate
import Feit.ImportedAlgebraCategoryMonCatShrinkR8
import Feit.ImportedAlgebraCategoryGrpShrinkR8
import Feit.ImportedCategoryTheoryMonoidalBraidedOppositeR8
import Feit.ImportedCategoryTheoryMonoidalComon_R8
import Feit.ImportedCategoryTheoryMonoidalCartesianShrinkYonedaR8
import Feit.ImportedCategoryTheoryMonoidalInternalLimitsR8
import Feit.ImportedCategoryTheoryMonoidalCartesianGrpLimitsR8

open Lean Elab Command
set_option pp.maxSteps 1000000

feit_assert_module_axioms Feit.ImportedAlgebraCategoryMonCatShrinkR8
feit_assert_module_axioms Feit.ImportedAlgebraCategoryGrpShrinkR8
feit_assert_module_axioms Feit.ImportedCategoryTheoryMonoidalBraidedOppositeR8
feit_assert_module_axioms Feit.ImportedCategoryTheoryMonoidalComon_R8
feit_assert_module_axioms Feit.ImportedCategoryTheoryMonoidalCartesianShrinkYonedaR8
feit_assert_module_axioms Feit.ImportedCategoryTheoryMonoidalInternalLimitsR8
feit_assert_module_axioms Feit.ImportedCategoryTheoryMonoidalCartesianGrpLimitsR8

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedAlgebraCategoryMonCatShrinkR8, `Feit.ImportedAlgebraCategoryGrpShrinkR8, `Feit.ImportedCategoryTheoryMonoidalBraidedOppositeR8, `Feit.ImportedCategoryTheoryMonoidalComon_R8, `Feit.ImportedCategoryTheoryMonoidalCartesianShrinkYonedaR8, `Feit.ImportedCategoryTheoryMonoidalInternalLimitsR8, `Feit.ImportedCategoryTheoryMonoidalCartesianGrpLimitsR8] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing serialized module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing serialized module data {moduleName}"
    for declaration in moduleData.constNames do
      liftTermElabM do
        let info ← getConstInfo declaration
        withOptions (fun options => (options.setBool `pp.explicit true).setBool `pp.universes true) do
          logInfo m!"FEIT_SERIALIZED_TYPE {moduleName} {declaration}: {info.type}"
