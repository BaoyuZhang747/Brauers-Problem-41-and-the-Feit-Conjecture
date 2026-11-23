import Feit.TypeA4PairSignedWeylActionR21
import Feit.TypeA4PairCartanSignsR21

/-! The same literal root-unit word realizes the original glued-lattice
reflection on the constructed signed Cartan realization. The equality holds
for every lattice vector, without assuming injectivity over the coefficient
ring or an identification with a finite group. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylCartanActionR21
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootColumnsR21
open TypeA4PairSignedWeylActionR21 TypeA4PairCartanSignsR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem simpleUnit_signedCartan (i j : Fin 8) :
    (simpleUnit k i).val.mulVecLin (signedCartanVector k j) =
      signedCartanVector k j - CartanMatrix.E₈ i j • signedCartanVector k i := by
  rw [signedCartanVector, map_zsmul, simpleUnit_cartan]
  exact signed_reflection_formula k i j

theorem simpleUnit_cartan_basis (i j : Fin 8) :
    (simpleUnit k i).val.mulVecLin (cartanRealization k (rootBasis j)) =
      cartanRealization k (simpleReflection i (rootBasis j)) := by
  rw [cartanRealization_basis, simpleUnit_signedCartan,
    cartanRealization_simpleReflection_basis]

theorem simpleUnit_cartanRealization (i : Fin 8) (x : glued) :
    (simpleUnit k i).val.mulVecLin (cartanRealization k x) =
      cartanRealization k (simpleReflection i x) := by
  let N : (Index → k) →ₗ[ℤ] (Index → k) :=
    (simpleUnit k i).val.mulVecLin.restrictScalars ℤ
  have h : N.comp (cartanRealization k) =
      (cartanRealization k).comp (simpleReflection i).toLinearMap := by
    apply rootBasis.ext
    intro j
    exact simpleUnit_cartan_basis k i j
  exact congrArg (fun f : glued →ₗ[ℤ] (Index → k) => f x) h

end Feit.TypeA4PairWeylCartanActionR21
