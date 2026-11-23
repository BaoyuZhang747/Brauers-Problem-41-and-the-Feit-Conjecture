import Feit.AxiomGate
import Feit.B3ConnectedOriginalBorelGeometryR50
import Feit.B3ConnectedOriginalFamilyMatchedR50

/-! First audit of the five original Borel deductions and exact twelve-family
dispatcher. The literal Jordan, primitive Borel/root and Spin/full-actor source
applications remain explicit. The retained n=2 upper/root/returns are native
intermediates, not background facts. Limited controls and bounded reports do
not assert original source inhabitation. All previous branch/upper audits are
reused without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  let declarations : Array Name := #[
    `Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_cover,
    `Feit.B3ConnectedOriginalBorelGeometryR50.square_class_square,
    `Feit.B3ConnectedOriginalBorelGeometryR50.original_odd_root_in_kernel,
    `Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_proper,
    `Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_all_field_powers,
    `Feit.B3ConnectedOriginalFamilyMatchedR50.original_family_matched]
  for declaration in declarations do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalBorelGeometryR50
feit_assert_module_axioms Feit.B3ConnectedOriginalFamilyMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_cover
feit_report_type Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_cover
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalBorelGeometryR50.square_class_square
feit_report_type Feit.B3ConnectedOriginalBorelGeometryR50.square_class_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalBorelGeometryR50.original_odd_root_in_kernel
feit_report_type Feit.B3ConnectedOriginalBorelGeometryR50.original_odd_root_in_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_proper
feit_report_type Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_proper
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_all_field_powers
feit_report_type Feit.B3ConnectedOriginalBorelGeometryR50.original_borel_all_field_powers
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalFamilyMatchedR50.original_family_matched
feit_report_type Feit.B3ConnectedOriginalFamilyMatchedR50.original_family_matched

run_cmd do
  let environment ← getEnv
  let modules : Array Name := #[`Feit.B3ConnectedOriginalBorelGeometryR50, `Feit.B3ConnectedOriginalFamilyMatchedR50]
  for moduleName in modules do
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
