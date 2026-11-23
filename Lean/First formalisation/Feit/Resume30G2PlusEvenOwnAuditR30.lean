import Feit.AxiomGate
import Feit.G2PlusPhiSixPrimeR29
import Feit.G2PlusSharedOrderPartR30
import Feit.G2PlusEvenFixedSubgroupR30
import Feit.PrincipalBlockOddExtensionR30
import Feit.G2PlusEvenOriginalCoverR30
import Feit.G2PlusOriginalEvenConclusionR30
import Feit.DudasMallePrincipalExtensionInputR30
import Feit.G2PlusPrincipalBlockAvailabilityInputR30

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.G2PlusPhiSixPrimeR29.exists_prime_order_six
  unless declaration.toString == "Feit.G2PlusPhiSixPrimeR29.exists_prime_order_six" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusPhiSixPrimeR29.power_order_three
  unless declaration.toString == "Feit.G2PlusPhiSixPrimeR29.power_order_three" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusPhiSixPrimeR29.exists_same_prime
  unless declaration.toString == "Feit.G2PlusPhiSixPrimeR29.exists_same_prime" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusSharedOrderPartR30.order_part_eq
  unless declaration.toString == "Feit.G2PlusSharedOrderPartR30.order_part_eq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusSharedOrderPartR30 `Feit.G2PlusSharedOrderPartR30.not_dvd_pow_sub_one
  unless declaration.toString == "_private.Feit.G2PlusSharedOrderPartR30.0.Feit.G2PlusSharedOrderPartR30.not_dvd_pow_sub_one" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.fixed_le_of_dvd
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.fixed_le_of_dvd" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.even_divisibility
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.even_divisibility" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_injective
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.automorphism_pow_val
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.automorphism_pow_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_fixed
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_fixed
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.outerLift_centralizes
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.outerLift_centralizes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.preimage_factorization
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.preimage_factorization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.normalSylow_image
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.normalSylow_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.normalSylow_factorization
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.normalSylow_factorization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.exists_shared_normal_sylow_cover
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.exists_shared_normal_sylow_cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_coe
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_coe" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.normalInclusion_val
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.normalInclusion_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.PrincipalBlockOddExtensionR30.principal_extension_invariant
  unless declaration.toString == "Feit.PrincipalBlockOddExtensionR30.principal_extension_invariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.PrincipalBlockOddExtensionR30.exists_rational_extension
  unless declaration.toString == "Feit.PrincipalBlockOddExtensionR30.exists_rational_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenOriginalCoverR30.exists_same_prime_cover
  unless declaration.toString == "Feit.G2PlusEvenOriginalCoverR30.exists_same_prime_cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenOriginalCoverR30.prime_not_dvd_index
  unless declaration.toString == "Feit.G2PlusEvenOriginalCoverR30.prime_not_dvd_index" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenOriginalCoverR30.quotient_cardinalities
  unless declaration.toString == "Feit.G2PlusEvenOriginalCoverR30.quotient_cardinalities" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_upper
  unless declaration.toString == "Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_upper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched_of_factor
  unless declaration.toString == "Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched_of_factor" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched
  unless declaration.toString == "Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DudasMallePrincipalExtensionInputR30.mapBlock_eq_of_principalAt
  unless declaration.toString == "Feit.DudasMallePrincipalExtensionInputR30.mapBlock_eq_of_principalAt" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DudasMallePrincipalExtensionInputR30.ordinarySupportedAt_principal_pullback_iff
  unless declaration.toString == "Feit.DudasMallePrincipalExtensionInputR30.ordinarySupportedAt_principal_pullback_iff" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.sharedSylow
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.sharedSylow" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.outerSubgroup
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.outerSubgroup" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.preimage
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.preimage" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.normalInPreimage
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.normalInPreimage" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.normalEquivPreimage
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.normalEquivPreimage" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.normalInclusion
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.normalInclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.outerLift
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.outerLift" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusEvenFixedSubgroupR30.normalSylow
  unless declaration.toString == "Feit.G2PlusEvenFixedSubgroupR30.normalSylow" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt
  unless declaration.toString == "Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DudasMallePrincipalExtensionInputR30.Input
  unless declaration.toString == "Feit.DudasMallePrincipalExtensionInputR30.Input" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input
  unless declaration.toString == "Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.G2PlusPhiSixPrimeR29, `Feit.G2PlusSharedOrderPartR30, `Feit.G2PlusEvenFixedSubgroupR30, `Feit.PrincipalBlockOddExtensionR30, `Feit.G2PlusEvenOriginalCoverR30, `Feit.G2PlusOriginalEvenConclusionR30, `Feit.DudasMallePrincipalExtensionInputR30, `Feit.G2PlusPrincipalBlockAvailabilityInputR30] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusPhiSixPrimeR29.exists_prime_order_six
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusPhiSixPrimeR29.power_order_three
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusPhiSixPrimeR29.exists_same_prime
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusSharedOrderPartR30.order_part_eq
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusSharedOrderPartR30 `Feit.G2PlusSharedOrderPartR30.not_dvd_pow_sub_one
  unless declaration.toString == "_private.Feit.G2PlusSharedOrderPartR30.0.Feit.G2PlusSharedOrderPartR30.not_dvd_pow_sub_one" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.fixed_le_of_dvd
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.even_divisibility
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.automorphism_pow_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.outerLift_centralizes
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.preimage_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.normalSylow_image
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.normalSylow_factorization
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.exists_shared_normal_sylow_cover
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_coe
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenFixedSubgroupR30.normalInclusion_val
feit_assert_no_direct_conclusion_hypothesis Feit.PrincipalBlockOddExtensionR30.principal_extension_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.PrincipalBlockOddExtensionR30.exists_rational_extension
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenOriginalCoverR30.exists_same_prime_cover
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenOriginalCoverR30.prime_not_dvd_index
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusEvenOriginalCoverR30.quotient_cardinalities
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_upper
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched_of_factor
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched
feit_assert_no_direct_conclusion_hypothesis Feit.DudasMallePrincipalExtensionInputR30.mapBlock_eq_of_principalAt
feit_assert_no_direct_conclusion_hypothesis Feit.DudasMallePrincipalExtensionInputR30.ordinarySupportedAt_principal_pullback_iff
run_cmd do
  let declaration := `Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_upper
  unless declaration.toString == "Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_upper" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched
  unless declaration.toString == "Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt
  unless declaration.toString == "Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.DudasMallePrincipalExtensionInputR30.Input
  unless declaration.toString == "Feit.DudasMallePrincipalExtensionInputR30.Input" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input
  unless declaration.toString == "Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_upper
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt
run_cmd do
  logInfo "FEIT_BODY_END Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.DudasMallePrincipalExtensionInputR30.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.DudasMallePrincipalExtensionInputR30.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.DudasMallePrincipalExtensionInputR30.Input"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input"
feit_assert_only_standard_axioms Feit.G2PlusPhiSixPrimeR29.exists_prime_order_six
feit_assert_only_standard_axioms Feit.G2PlusPhiSixPrimeR29.power_order_three
feit_assert_only_standard_axioms Feit.G2PlusPhiSixPrimeR29.exists_same_prime
feit_assert_only_standard_axioms Feit.G2PlusSharedOrderPartR30.order_part_eq
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusSharedOrderPartR30 `Feit.G2PlusSharedOrderPartR30.not_dvd_pow_sub_one
  unless declaration.toString == "_private.Feit.G2PlusSharedOrderPartR30.0.Feit.G2PlusSharedOrderPartR30.not_dvd_pow_sub_one" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.fixed_le_of_dvd
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.even_divisibility
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_injective
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.automorphism_pow_val
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion_fixed
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_fixed
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.outerLift_centralizes
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.preimage_factorization
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.normalSylow_image
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.normalSylow_factorization
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.exists_shared_normal_sylow_cover
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.sharedSylow_coe
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.normalInclusion_val
feit_assert_only_standard_axioms Feit.PrincipalBlockOddExtensionR30.principal_extension_invariant
feit_assert_only_standard_axioms Feit.PrincipalBlockOddExtensionR30.exists_rational_extension
feit_assert_only_standard_axioms Feit.G2PlusEvenOriginalCoverR30.exists_same_prime_cover
feit_assert_only_standard_axioms Feit.G2PlusEvenOriginalCoverR30.prime_not_dvd_index
feit_assert_only_standard_axioms Feit.G2PlusEvenOriginalCoverR30.quotient_cardinalities
feit_assert_only_standard_axioms Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_upper
feit_assert_only_standard_axioms Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched_of_factor
feit_assert_only_standard_axioms Feit.G2PlusOriginalEvenConclusionR30.exists_original_even_matched
feit_assert_only_standard_axioms Feit.DudasMallePrincipalExtensionInputR30.mapBlock_eq_of_principalAt
feit_assert_only_standard_axioms Feit.DudasMallePrincipalExtensionInputR30.ordinarySupportedAt_principal_pullback_iff
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.fixedInclusion
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.sharedSylow
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.outerSubgroup
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.preimage
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.normalInPreimage
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.normalEquivPreimage
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.normalInclusion
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.outerLift
feit_assert_only_standard_axioms Feit.G2PlusEvenFixedSubgroupR30.normalSylow
feit_assert_only_standard_axioms Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt
feit_assert_only_standard_axioms Feit.DudasMallePrincipalExtensionInputR30.Input
feit_assert_only_standard_axioms Feit.G2PlusPrincipalBlockAvailabilityInputR30.Input
feit_assert_module_axioms Feit.G2PlusPhiSixPrimeR29
feit_assert_module_axioms Feit.G2PlusSharedOrderPartR30
feit_assert_module_axioms Feit.G2PlusEvenFixedSubgroupR30
feit_assert_module_axioms Feit.PrincipalBlockOddExtensionR30
feit_assert_module_axioms Feit.G2PlusEvenOriginalCoverR30
feit_assert_module_axioms Feit.G2PlusOriginalEvenConclusionR30
feit_assert_module_axioms Feit.DudasMallePrincipalExtensionInputR30
feit_assert_module_axioms Feit.G2PlusPrincipalBlockAvailabilityInputR30
