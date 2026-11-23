import Feit.AxiomGate
import Feit.ReeFin21PopulationR55

/-! First new-only audit of the exact Ree finite21 population.
The retained original branch proofs are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.ReeFin21PopulationR55.RawSyntax.rawNames,
      `Feit.ReeFin21PopulationR55.RawSyntax.rejectUnresolved,
      `Feit.ReeFin21PopulationR55.RawSyntax.checkedCaller,
      `Feit.ReeFin21PopulationR55.RawSyntax.contextType,
      `Feit.ReeFin21PopulationR55.RawSyntax.elabRawContext,
      `Feit.ReeFin21PopulationR55.RawSyntax.elabRawApply,
      `Feit.ReeFin21PopulationR55.RawCubicContext,
      `Feit.ReeFin21PopulationR55.from_rawCubicContext,
      `Feit.ReeFin21PopulationR55.rowKind,
      `Feit.ReeFin21PopulationR55.rowField,
      `Feit.ReeFin21PopulationR55.cubicIndex,
      `Feit.ReeFin21PopulationR55.cubicIndex_kind,
      `Feit.ReeFin21PopulationR55.cubic_index_of_kind,
      `Feit.ReeFin21PopulationR55.cubic_field,
      `Feit.ReeFin21PopulationR55.fixedElement,
      `Feit.ReeFin21PopulationR55.fixedElement_order,
      `Feit.ReeFin21PopulationR55.fixedElement_invariant,
      `Feit.ReeFin21PopulationR55.CubicData,
      `Feit.ReeFin21PopulationR55.row_relation,
      `Feit.ReeFin21PopulationR55.original_unipotent_relation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeFin21PopulationR55
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.from_rawCubicContext
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.cubicIndex_kind
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.cubic_index_of_kind
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.cubic_field
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.fixedElement_order
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.fixedElement_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.row_relation
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFin21PopulationR55.original_unipotent_relation
feit_report_type Feit.ReeFin21PopulationR55.RawSyntax.rawNames
#print Feit.ReeFin21PopulationR55.RawSyntax.rawNames
feit_report_type Feit.ReeFin21PopulationR55.RawSyntax.rejectUnresolved
#print Feit.ReeFin21PopulationR55.RawSyntax.rejectUnresolved
feit_report_type Feit.ReeFin21PopulationR55.RawSyntax.checkedCaller
#print Feit.ReeFin21PopulationR55.RawSyntax.checkedCaller
feit_report_type Feit.ReeFin21PopulationR55.RawSyntax.contextType
#print Feit.ReeFin21PopulationR55.RawSyntax.contextType
feit_report_type Feit.ReeFin21PopulationR55.RawSyntax.elabRawContext
#print Feit.ReeFin21PopulationR55.RawSyntax.elabRawContext
feit_report_type Feit.ReeFin21PopulationR55.RawSyntax.elabRawApply
#print Feit.ReeFin21PopulationR55.RawSyntax.elabRawApply
feit_report_type Feit.ReeFin21PopulationR55.RawCubicContext
#print Feit.ReeFin21PopulationR55.RawCubicContext
feit_report_type Feit.ReeFin21PopulationR55.from_rawCubicContext
#print Feit.ReeFin21PopulationR55.from_rawCubicContext
feit_report_type Feit.ReeFin21PopulationR55.rowKind
#print Feit.ReeFin21PopulationR55.rowKind
feit_report_type Feit.ReeFin21PopulationR55.rowField
#print Feit.ReeFin21PopulationR55.rowField
feit_report_type Feit.ReeFin21PopulationR55.cubicIndex
#print Feit.ReeFin21PopulationR55.cubicIndex
feit_report_type Feit.ReeFin21PopulationR55.cubicIndex_kind
#print Feit.ReeFin21PopulationR55.cubicIndex_kind
feit_report_type Feit.ReeFin21PopulationR55.cubic_index_of_kind
#print Feit.ReeFin21PopulationR55.cubic_index_of_kind
feit_report_type Feit.ReeFin21PopulationR55.cubic_field
#print Feit.ReeFin21PopulationR55.cubic_field
feit_report_type Feit.ReeFin21PopulationR55.fixedElement
#print Feit.ReeFin21PopulationR55.fixedElement
feit_report_type Feit.ReeFin21PopulationR55.fixedElement_order
#print Feit.ReeFin21PopulationR55.fixedElement_order
feit_report_type Feit.ReeFin21PopulationR55.fixedElement_invariant
#print Feit.ReeFin21PopulationR55.fixedElement_invariant
feit_report_type Feit.ReeFin21PopulationR55.CubicData
#print Feit.ReeFin21PopulationR55.CubicData
feit_report_type Feit.ReeFin21PopulationR55.row_relation
#print Feit.ReeFin21PopulationR55.row_relation
feit_report_type Feit.ReeFin21PopulationR55.original_unipotent_relation
#print Feit.ReeFin21PopulationR55.original_unipotent_relation
feit_report_type Feit.ReeFin21PopulationR55.Kind
feit_report_type Feit.ReeFin21PopulationR55.TableData

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.ReeFin21PopulationR55
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
