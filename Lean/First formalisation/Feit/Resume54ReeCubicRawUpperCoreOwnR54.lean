import Feit.AxiomGate
import Feit.ReeCubicRawUpperCoreR54

/-! First new-only audit of the extracted cubic phase/abstract upper core.
The retained original branch proofs are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.ReeCubicOriginalSourceR54.K3,
      `Feit.ReeCubicOriginalSourceR54.hK3,
      `Feit.ReeCubicOriginalSourceR54.omega,
      `Feit.ReeCubicOriginalSourceR54.omega_primitive,
      `Feit.ReeCubicOriginalSourceR54.omegaClosure,
      `Feit.ReeCubicOriginalSourceR54.omegaClosure_primitive,
      `Feit.ReeCubicOriginalSourceR54.alpha,
      `Feit.ReeCubicOriginalSourceR54.alpha_spec,
      `Feit.ReeCubicOriginalSourceR54.Internal.GenericUpper.raw_upper_returns] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeCubicRawUpperCoreR54
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicOriginalSourceR54.omega_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicOriginalSourceR54.omegaClosure_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicOriginalSourceR54.alpha_spec
feit_assert_no_direct_conclusion_hypothesis Feit.ReeCubicOriginalSourceR54.Internal.GenericUpper.raw_upper_returns
feit_report_type Feit.ReeCubicOriginalSourceR54.K3
#print Feit.ReeCubicOriginalSourceR54.K3
feit_report_type Feit.ReeCubicOriginalSourceR54.hK3
#print Feit.ReeCubicOriginalSourceR54.hK3
feit_report_type Feit.ReeCubicOriginalSourceR54.omega
#print Feit.ReeCubicOriginalSourceR54.omega
feit_report_type Feit.ReeCubicOriginalSourceR54.omega_primitive
#print Feit.ReeCubicOriginalSourceR54.omega_primitive
feit_report_type Feit.ReeCubicOriginalSourceR54.omegaClosure
#print Feit.ReeCubicOriginalSourceR54.omegaClosure
feit_report_type Feit.ReeCubicOriginalSourceR54.omegaClosure_primitive
#print Feit.ReeCubicOriginalSourceR54.omegaClosure_primitive
feit_report_type Feit.ReeCubicOriginalSourceR54.alpha
#print Feit.ReeCubicOriginalSourceR54.alpha
feit_report_type Feit.ReeCubicOriginalSourceR54.alpha_spec
#print Feit.ReeCubicOriginalSourceR54.alpha_spec
feit_report_type Feit.ReeCubicOriginalSourceR54.Internal.GenericUpper.raw_upper_returns
#print Feit.ReeCubicOriginalSourceR54.Internal.GenericUpper.raw_upper_returns

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.ReeCubicRawUpperCoreR54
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
