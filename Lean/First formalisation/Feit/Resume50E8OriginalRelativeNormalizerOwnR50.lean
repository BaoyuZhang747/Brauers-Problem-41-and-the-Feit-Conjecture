import Feit.AxiomGate
import Feit.E8InvertedOriginalRelativeNormalizerR50

/-! New-only exact original relative-normalizer audit. The same central
parameter and unipotent fixation derive the original stabilizer and literal
quotient image; original root/normalizer dictionary and table application
remain explicit. No earlier central-twist or matrix-range audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8InvertedOriginalRelativeNormalizerR50.original_stabilizer_intersection,
      `Feit.E8InvertedOriginalRelativeNormalizerR50.original_stabilizer_eq,
      `Feit.E8InvertedOriginalRelativeNormalizerR50.original_relative_image_eq,
      `Feit.E8InvertedOriginalRelativeNormalizerR50.originalRelativeEquiv,
      `Feit.E8InvertedOriginalRelativeNormalizerR50.originalRelativeEquiv_val] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalRelativeNormalizerR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalRelativeNormalizerR50.original_stabilizer_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalRelativeNormalizerR50.original_stabilizer_eq
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalRelativeNormalizerR50.original_relative_image_eq
feit_report_type Feit.E8InvertedOriginalRelativeNormalizerR50.original_stabilizer_intersection
feit_report_type Feit.E8InvertedOriginalRelativeNormalizerR50.original_stabilizer_eq
feit_report_type Feit.E8InvertedOriginalRelativeNormalizerR50.original_relative_image_eq
feit_report_type Feit.E8InvertedOriginalRelativeNormalizerR50.originalRelativeEquiv
feit_report_type Feit.E8InvertedOriginalRelativeNormalizerR50.originalRelativeEquiv_val
#print Feit.E8InvertedOriginalRelativeNormalizerR50.original_stabilizer_intersection
#print Feit.E8InvertedOriginalRelativeNormalizerR50.original_relative_image_eq

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8InvertedOriginalRelativeNormalizerR50] do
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
