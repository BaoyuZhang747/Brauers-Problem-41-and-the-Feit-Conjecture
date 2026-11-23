import Feit.AxiomGate
import Feit.HigherBSingletonPrimeTorusLineR54

/-! First new-only audit of the original singleton C8p and third-torus carrier/line construction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonPrimeTorusLineR54.torusSL,
      `Feit.HigherBSingletonPrimeTorusLineR54.torusSL_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.torusSL_commutes_third,
      `Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct,
      `Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.Factors,
      `Feit.HigherBSingletonPrimeTorusLineR54.coordinates,
      `Feit.HigherBSingletonPrimeTorusLineR54.coordinates_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.fullMap,
      `Feit.HigherBSingletonPrimeTorusLineR54.fullMap_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.Squares,
      `Feit.HigherBSingletonPrimeTorusLineR54.lowerMap,
      `Feit.HigherBSingletonPrimeTorusLineR54.lowerMap_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.fullMap_spinor,
      `Feit.HigherBSingletonPrimeTorusLineR54.original_kernel_intersection,
      `Feit.HigherBSingletonPrimeTorusLineR54.original_product_line] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonPrimeTorusLineR54
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.torusSL
#print Feit.HigherBSingletonPrimeTorusLineR54.torusSL

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.torusSL_injective
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.torusSL_injective
#print Feit.HigherBSingletonPrimeTorusLineR54.torusSL_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.torusSL_commutes_third
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.torusSL_commutes_third
#print Feit.HigherBSingletonPrimeTorusLineR54.torusSL_commutes_third

feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct
#print Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct_injective
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct_injective
#print Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct_injective

feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.Factors
#print Feit.HigherBSingletonPrimeTorusLineR54.Factors

feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.coordinates
#print Feit.HigherBSingletonPrimeTorusLineR54.coordinates

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.coordinates_injective
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.coordinates_injective
#print Feit.HigherBSingletonPrimeTorusLineR54.coordinates_injective

feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.fullMap
#print Feit.HigherBSingletonPrimeTorusLineR54.fullMap

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.fullMap_injective
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.fullMap_injective
#print Feit.HigherBSingletonPrimeTorusLineR54.fullMap_injective

feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.Squares
#print Feit.HigherBSingletonPrimeTorusLineR54.Squares

feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.lowerMap
#print Feit.HigherBSingletonPrimeTorusLineR54.lowerMap

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.lowerMap_injective
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.lowerMap_injective
#print Feit.HigherBSingletonPrimeTorusLineR54.lowerMap_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.fullMap_spinor
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.fullMap_spinor
#print Feit.HigherBSingletonPrimeTorusLineR54.fullMap_spinor

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.original_kernel_intersection
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.original_kernel_intersection
#print Feit.HigherBSingletonPrimeTorusLineR54.original_kernel_intersection

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonPrimeTorusLineR54.original_product_line
feit_report_type Feit.HigherBSingletonPrimeTorusLineR54.original_product_line
#print Feit.HigherBSingletonPrimeTorusLineR54.original_product_line

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonPrimeTorusLineR54.torusSL,
      `Feit.HigherBSingletonPrimeTorusLineR54.torusSL_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.torusSL_commutes_third,
      `Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct,
      `Feit.HigherBSingletonPrimeTorusLineR54.matrixProduct_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.Factors,
      `Feit.HigherBSingletonPrimeTorusLineR54.coordinates,
      `Feit.HigherBSingletonPrimeTorusLineR54.coordinates_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.fullMap,
      `Feit.HigherBSingletonPrimeTorusLineR54.fullMap_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.Squares,
      `Feit.HigherBSingletonPrimeTorusLineR54.lowerMap,
      `Feit.HigherBSingletonPrimeTorusLineR54.lowerMap_injective,
      `Feit.HigherBSingletonPrimeTorusLineR54.fullMap_spinor,
      `Feit.HigherBSingletonPrimeTorusLineR54.original_kernel_intersection,
      `Feit.HigherBSingletonPrimeTorusLineR54.original_product_line] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonPrimeTorusLineR54] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

