import Feit.AxiomGate
import Feit.CarterOriginalCommutantInterfaceR25
import Feit.CommutantIsotypicExtensionR25
import Feit.CarterOriginalFieldResponseR25
import Feit.HeckeCommutantIsotypicTransportR25
import Feit.CarterOriginalFieldOperatorR25
import Feit.CyclicNormalEquivalenceTransportR24
import Feit.HeckeCommutantAmbientRangeR25
import Feit.CarterOriginalAmbientInductionR25

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section

run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.field_commute
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CommutantIsotypicExtensionR25.exists_constituent_extension
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalFieldResponseR25.exists_return
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeCommutantIsotypicTransportR25.exists_named_return
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalFieldOperatorR25.field_conjugation
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalFieldOperatorR25.field_period
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.carrier
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.action
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.actionModuleAddCommGroup
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.algebraCarrier
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.algebraRing
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.algebraAlgebra
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalCommutantInterfaceR25.realization
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeCommutantIsotypicTransportR25.primitiveExtension
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeCommutantIsotypicTransportR25.componentExtension
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalFieldOperatorR25.fieldUnit
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalFieldOperatorR25.extension
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclicNormalEquivalenceTransportR24.extension
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HeckeCommutantAmbientRangeR25.inclusion
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CarterOriginalAmbientInductionR25.inductionEquiv
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.CarterOriginalCommutantInterfaceR25, `Feit.CommutantIsotypicExtensionR25, `Feit.CarterOriginalFieldResponseR25, `Feit.HeckeCommutantIsotypicTransportR25, `Feit.CarterOriginalFieldOperatorR25, `Feit.CyclicNormalEquivalenceTransportR24, `Feit.HeckeCommutantAmbientRangeR25, `Feit.CarterOriginalAmbientInductionR25] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalCommutantInterfaceR25.field_commute
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.field_commute
feit_assert_no_direct_conclusion_hypothesis Feit.CommutantIsotypicExtensionR25.exists_constituent_extension
feit_report_type Feit.CommutantIsotypicExtensionR25.exists_constituent_extension
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalFieldResponseR25.exists_return
feit_report_type Feit.CarterOriginalFieldResponseR25.exists_return
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeCommutantIsotypicTransportR25.exists_named_return
feit_report_type Feit.HeckeCommutantIsotypicTransportR25.exists_named_return
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalFieldOperatorR25.field_conjugation
feit_report_type Feit.CarterOriginalFieldOperatorR25.field_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.CarterOriginalFieldOperatorR25.field_period
feit_report_type Feit.CarterOriginalFieldOperatorR25.field_period
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.carrier
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.action
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.actionModuleAddCommGroup
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.algebraCarrier
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.algebraRing
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.algebraAlgebra
feit_report_type Feit.CarterOriginalCommutantInterfaceR25.realization
feit_report_type Feit.HeckeCommutantIsotypicTransportR25.primitiveExtension
feit_report_type Feit.HeckeCommutantIsotypicTransportR25.componentExtension
feit_report_type Feit.CarterOriginalFieldOperatorR25.fieldUnit
feit_report_type Feit.CarterOriginalFieldOperatorR25.extension
feit_report_type Feit.CyclicNormalEquivalenceTransportR24.extension
feit_report_type Feit.HeckeCommutantAmbientRangeR25.inclusion
feit_report_type Feit.CarterOriginalAmbientInductionR25.inductionEquiv
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalCommutantInterfaceR25.carrier"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalCommutantInterfaceR25.carrier
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalCommutantInterfaceR25.carrier"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalCommutantInterfaceR25.action"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalCommutantInterfaceR25.action
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalCommutantInterfaceR25.action"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalCommutantInterfaceR25.actionModuleAddCommGroup"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalCommutantInterfaceR25.actionModuleAddCommGroup
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalCommutantInterfaceR25.actionModuleAddCommGroup"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalCommutantInterfaceR25.algebraCarrier"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalCommutantInterfaceR25.algebraCarrier
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalCommutantInterfaceR25.algebraCarrier"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalCommutantInterfaceR25.algebraRing"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalCommutantInterfaceR25.algebraRing
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalCommutantInterfaceR25.algebraRing"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalCommutantInterfaceR25.algebraAlgebra"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalCommutantInterfaceR25.algebraAlgebra
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalCommutantInterfaceR25.algebraAlgebra"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalCommutantInterfaceR25.realization"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalCommutantInterfaceR25.realization
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalCommutantInterfaceR25.realization"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeCommutantIsotypicTransportR25.primitiveExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeCommutantIsotypicTransportR25.primitiveExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeCommutantIsotypicTransportR25.primitiveExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeCommutantIsotypicTransportR25.componentExtension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeCommutantIsotypicTransportR25.componentExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeCommutantIsotypicTransportR25.componentExtension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalFieldOperatorR25.fieldUnit"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalFieldOperatorR25.fieldUnit
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalFieldOperatorR25.fieldUnit"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalFieldOperatorR25.extension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalFieldOperatorR25.extension
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalFieldOperatorR25.extension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CyclicNormalEquivalenceTransportR24.extension"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CyclicNormalEquivalenceTransportR24.extension
run_cmd do
  logInfo "FEIT_BODY_END Feit.CyclicNormalEquivalenceTransportR24.extension"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.HeckeCommutantAmbientRangeR25.inclusion"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.HeckeCommutantAmbientRangeR25.inclusion
run_cmd do
  logInfo "FEIT_BODY_END Feit.HeckeCommutantAmbientRangeR25.inclusion"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterOriginalAmbientInductionR25.inductionEquiv"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterOriginalAmbientInductionR25.inductionEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterOriginalAmbientInductionR25.inductionEquiv"
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.field_commute
feit_assert_only_standard_axioms Feit.CommutantIsotypicExtensionR25.exists_constituent_extension
feit_assert_only_standard_axioms Feit.CarterOriginalFieldResponseR25.exists_return
feit_assert_only_standard_axioms Feit.HeckeCommutantIsotypicTransportR25.exists_named_return
feit_assert_only_standard_axioms Feit.CarterOriginalFieldOperatorR25.field_conjugation
feit_assert_only_standard_axioms Feit.CarterOriginalFieldOperatorR25.field_period
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.carrier
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.action
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.actionModuleAddCommGroup
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.algebraCarrier
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.algebraRing
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.algebraAlgebra
feit_assert_only_standard_axioms Feit.CarterOriginalCommutantInterfaceR25.realization
feit_assert_only_standard_axioms Feit.HeckeCommutantIsotypicTransportR25.primitiveExtension
feit_assert_only_standard_axioms Feit.HeckeCommutantIsotypicTransportR25.componentExtension
feit_assert_only_standard_axioms Feit.CarterOriginalFieldOperatorR25.fieldUnit
feit_assert_only_standard_axioms Feit.CarterOriginalFieldOperatorR25.extension
feit_assert_only_standard_axioms Feit.CyclicNormalEquivalenceTransportR24.extension
feit_assert_only_standard_axioms Feit.HeckeCommutantAmbientRangeR25.inclusion
feit_assert_only_standard_axioms Feit.CarterOriginalAmbientInductionR25.inductionEquiv
feit_assert_module_axioms Feit.CarterOriginalCommutantInterfaceR25
feit_assert_module_axioms Feit.CommutantIsotypicExtensionR25
feit_assert_module_axioms Feit.CarterOriginalFieldResponseR25
feit_assert_module_axioms Feit.HeckeCommutantIsotypicTransportR25
feit_assert_module_axioms Feit.CarterOriginalFieldOperatorR25
feit_assert_module_axioms Feit.CyclicNormalEquivalenceTransportR24
feit_assert_module_axioms Feit.HeckeCommutantAmbientRangeR25
feit_assert_module_axioms Feit.CarterOriginalAmbientInductionR25
