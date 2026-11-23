import Feit.AxiomGate
import Feit.TrialityFixedBorelGeometryR55

/-! Focused new-only stored-expression audit of the literal fixed Borel subgroups, projection fixedness and geometry laws. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityFixedBorelGeometryR55.fixedPart,
      `Feit.TrialityFixedBorelGeometryR55.ambientHom,
      `Feit.TrialityFixedBorelGeometryR55.fixedPart_le,
      `Feit.TrialityFixedBorelGeometryR55.fixedPart_disjoint,
      `Feit.TrialityFixedBorelGeometryR55.subgroupOf_eq_comap,
      `Feit.TrialityFixedBorelGeometryR55.fixedPart_normal,
      `Feit.TrialityFixedBorelGeometryR55.projection_fixed,
      `Feit.TrialityFixedBorelGeometryR55.fixed_factor,
      `Feit.TrialityFixedBorelGeometryR55.fixedPart_stable,
      `Feit.TrialityFixedBorelGeometryR55.fixed_borel_geometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected stored value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityFixedBorelGeometryR55
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.fixedPart_le
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.fixedPart_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.subgroupOf_eq_comap
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.fixedPart_normal
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.projection_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.fixed_factor
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.fixedPart_stable
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityFixedBorelGeometryR55.fixed_borel_geometry

feit_report_type Feit.TrialityFixedBorelGeometryR55.fixedPart
#print Feit.TrialityFixedBorelGeometryR55.fixedPart
feit_report_type Feit.TrialityFixedBorelGeometryR55.ambientHom
#print Feit.TrialityFixedBorelGeometryR55.ambientHom
feit_report_type Feit.TrialityFixedBorelGeometryR55.fixedPart_le
#print Feit.TrialityFixedBorelGeometryR55.fixedPart_le
feit_report_type Feit.TrialityFixedBorelGeometryR55.fixedPart_disjoint
#print Feit.TrialityFixedBorelGeometryR55.fixedPart_disjoint
feit_report_type Feit.TrialityFixedBorelGeometryR55.subgroupOf_eq_comap
#print Feit.TrialityFixedBorelGeometryR55.subgroupOf_eq_comap
feit_report_type Feit.TrialityFixedBorelGeometryR55.fixedPart_normal
#print Feit.TrialityFixedBorelGeometryR55.fixedPart_normal
feit_report_type Feit.TrialityFixedBorelGeometryR55.projection_fixed
#print Feit.TrialityFixedBorelGeometryR55.projection_fixed
feit_report_type Feit.TrialityFixedBorelGeometryR55.fixed_factor
#print Feit.TrialityFixedBorelGeometryR55.fixed_factor
feit_report_type Feit.TrialityFixedBorelGeometryR55.fixedPart_stable
#print Feit.TrialityFixedBorelGeometryR55.fixedPart_stable
feit_report_type Feit.TrialityFixedBorelGeometryR55.fixed_borel_geometry
#print Feit.TrialityFixedBorelGeometryR55.fixed_borel_geometry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityFixedBorelGeometryR55] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
