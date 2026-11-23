import Feit.B3LinearOriginalDiagonalAveragesR50

/-! The literal finite torus-coordinate part of the original B3 diagonal
representative changes. Permutations have product correction 1; inverse
permutations have correction product P^-2. These are source-coordinate
identities, before applying the original order-four inducing character. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalTorusCorrectionsR50

variable {H : Type*} [CommGroup H]

def permutationCorrection (w : Equiv.Perm (Fin 3)) (a : Fin 3 → H) : Fin 3 → H :=
  fun i => a (w i) * (a i)⁻¹

def inversePermutationCorrection (w : Equiv.Perm (Fin 3)) (a : Fin 3 → H) : Fin 3 → H :=
  fun i => (a (w i))⁻¹ * (a i)⁻¹

theorem permutation_product (w : Equiv.Perm (Fin 3)) (a : Fin 3 → H) :
    (∏ i, permutationCorrection w a i)=1 := by
  simp only [permutationCorrection, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Equiv.prod_comp w a, mul_inv_cancel]

theorem inverse_permutation_product (w : Equiv.Perm (Fin 3)) (a : Fin 3 → H) :
    (∏ i, inversePermutationCorrection w a i)=((∏ i, a i)^2)⁻¹ := by
  simp only [inversePermutationCorrection, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Equiv.prod_comp w a, pow_two, mul_inv_rev]

theorem permutation_inverse_product (w : Equiv.Perm (Fin 3)) (a : Fin 3 → H) :
    (∏ i, (permutationCorrection w a i)⁻¹)=1 := by
  rw [Finset.prod_inv_distrib,permutation_product,inv_one]

theorem inverse_permutation_inverse_product (w : Equiv.Perm (Fin 3)) (a : Fin 3 → H) :
    (∏ i, (inversePermutationCorrection w a i)⁻¹)=(∏ i, a i)^2 := by
  rw [Finset.prod_inv_distrib,inverse_permutation_product,inv_inv]

set_option pp.maxSteps 20000 in
#check permutation_product
set_option pp.maxSteps 20000 in
#check inverse_permutation_inverse_product
end Feit.B3LinearOriginalTorusCorrectionsR50
