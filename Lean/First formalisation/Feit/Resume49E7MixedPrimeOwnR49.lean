import Feit.AxiomGate
import Feit.E7MixedOriginalPrimeLeviR49
import Feit.E7MixedOriginalPrimeCoordinatesR49

/-! New-only mixed E7 literal L0 construction and coordinate audit.
Eighteen selected serialized values, two module gates/inventories, four
limited direct-premise controls and bounded type reports. The actual pinned
prime-field Levi embedding remains precise structural input; this audit does
not supply centre separation, the Lang witness or H/M geometry. No old matrix,
cyclic line or arithmetic proof replay. Printed reports may elide expressions;
serialized type/value placeholder checks and axiom gates remain exact. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalPrimeLeviR49.Levi,
    `Feit.E7MixedOriginalPrimeLeviR49.Factors,
    `Feit.E7MixedOriginalPrimeLeviR49.factorsInclusion,
    `Feit.E7MixedOriginalPrimeLeviR49.factorsInclusion_injective,
    `Feit.E7MixedOriginalPrimeLeviR49.embedding,
    `Feit.E7MixedOriginalPrimeLeviR49.lower,
    `Feit.E7MixedOriginalPrimeLeviR49.lowerEquiv,
    `Feit.E7MixedOriginalPrimeLeviR49.c,
    `Feit.E7MixedOriginalPrimeLeviR49.u,
    `Feit.E7MixedOriginalPrimeLeviR49.c_val,
    `Feit.E7MixedOriginalPrimeLeviR49.u_val,
    `Feit.E7MixedOriginalPrimeLeviR49.c_order,
    `Feit.E7MixedOriginalPrimeLeviR49.u_order,
    `Feit.E7MixedOriginalPrimeLeviR49.c_u_commute,
    `Feit.E7MixedOriginalPrimeLeviR49.lower_fixed,
    `Feit.E7MixedOriginalPrimeLeviR49.exists_original_line,
    `Feit.E7MixedOriginalPrimeCoordinatesR49.lower_commutative,
    `Feit.E7MixedOriginalPrimeCoordinatesR49.lower_bounded_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalPrimeLeviR49
feit_assert_module_axioms Feit.E7MixedOriginalPrimeCoordinatesR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPrimeLeviR49.exists_original_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPrimeLeviR49.lower_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPrimeCoordinatesR49.lower_commutative
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPrimeCoordinatesR49.lower_bounded_coordinates
feit_report_type Feit.E7MixedOriginalPrimeLeviR49.exists_original_line
feit_report_type Feit.E7MixedOriginalPrimeLeviR49.lower_fixed
feit_report_type Feit.E7MixedOriginalPrimeCoordinatesR49.lower_commutative
feit_report_type Feit.E7MixedOriginalPrimeCoordinatesR49.lower_bounded_coordinates
#print Feit.E7MixedOriginalPrimeLeviR49.lowerEquiv
#print Feit.E7MixedOriginalPrimeLeviR49.c
#print Feit.E7MixedOriginalPrimeLeviR49.u

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalPrimeLeviR49, `Feit.E7MixedOriginalPrimeCoordinatesR49] do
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
