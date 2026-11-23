import Feit.AxiomGate
import Feit.AlgebraicFppfBackgroundR56

/-! First audit of a definition-only precise background interface. No Statement inhabitant. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.AlgebraicFppfBackgroundR56.LocallyFinitelyPresented,
      `Feit.AlgebraicFppfBackgroundR56.Fppf] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.AlgebraicFppfBackgroundR56
feit_report_type Feit.AlgebraicFppfBackgroundR56.LocallyFinitelyPresented
#print Feit.AlgebraicFppfBackgroundR56.LocallyFinitelyPresented
feit_report_type Feit.AlgebraicFppfBackgroundR56.Fppf
#print Feit.AlgebraicFppfBackgroundR56.Fppf

feit_report_type Feit.AlgebraicFppfBackgroundR56.Statement
feit_report_type Feit.AlgebraicFppfBackgroundR56.Statement.mk
feit_report_type Feit.AlgebraicFppfBackgroundR56.Statement.lfp_over_field
feit_report_type Feit.AlgebraicFppfBackgroundR56.Statement.lfp_baseChange
feit_report_type Feit.AlgebraicFppfBackgroundR56.Statement.lfp_comp
feit_report_type Feit.AlgebraicFppfBackgroundR56.Statement.flat_baseChange
feit_report_type Feit.AlgebraicFppfBackgroundR56.Statement.flat_comp
#print Feit.AlgebraicFppfBackgroundR56.Statement

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.AlgebraicFppfBackgroundR56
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
