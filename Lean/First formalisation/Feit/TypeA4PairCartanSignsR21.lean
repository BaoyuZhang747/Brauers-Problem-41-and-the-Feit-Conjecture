import Feit.TypeA4PairRootColumnsR21

/-! Explicit bipartite signs for the actual eight Cartan labels. The original
integral root basis is realized by signed Cartan vectors, and its reflection
formula is compared with the positive-coefficient matrix convention. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCartanSignsR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20
open TypeA4PairE8ReflectionsR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21

def cartanSign : Fin 8 → ℤ := ![1, -1, -1, 1, -1, 1, -1, 1]

theorem cartanSign_square (i : Fin 8) : cartanSign i * cartanSign i = 1 := by
  fin_cases i <;> decide

theorem cartanSign_abs_entry (i j : Fin 8) :
    cartanSign j * |CartanMatrix.E₈ i j| = CartanMatrix.E₈ i j * cartanSign i := by
  fin_cases i <;> fin_cases j <;> decide

variable (k : Type*) [CommRing k]

def signedCartanVector (i : Fin 8) : Index → k := cartanSign i • cartanVector k i

theorem cartanSign_signedCartanVector (i : Fin 8) :
    cartanSign i • signedCartanVector k i = cartanVector k i := by
  rw [signedCartanVector, smul_smul, cartanSign_square, one_smul]

theorem signed_reflection_formula (i j : Fin 8) :
    cartanSign j • (cartanVector k j - |CartanMatrix.E₈ i j| • cartanVector k i) =
      signedCartanVector k j - CartanMatrix.E₈ i j • signedCartanVector k i := by
  simp only [signedCartanVector, smul_sub, smul_smul, cartanSign_abs_entry]

def cartanRealization : glued →ₗ[ℤ] (Index → k) :=
  rootBasis.constr ℤ (signedCartanVector k)

theorem cartanRealization_basis (i : Fin 8) :
    cartanRealization k (rootBasis i) = signedCartanVector k i :=
  rootBasis.constr_basis ℤ (signedCartanVector k) i

theorem cartanRealization_simpleReflection_basis (i j : Fin 8) :
    cartanRealization k (simpleReflection i (rootBasis j)) =
      signedCartanVector k j - CartanMatrix.E₈ i j • signedCartanVector k i := by
  rw [simpleReflection_basis, map_sub, map_smul, cartanRealization_basis,
    cartanRealization_basis]

theorem cartanRealization_positive_formula (i j : Fin 8) :
    cartanRealization k (simpleReflection i (rootBasis j)) =
      cartanSign j •
        (cartanVector k j - |CartanMatrix.E₈ i j| • cartanVector k i) := by
  rw [cartanRealization_simpleReflection_basis, signed_reflection_formula]

end Feit.TypeA4PairCartanSignsR21
