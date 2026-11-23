import Feit.TypeA4PairE8BasisR20
import Feit.TypeA4PairGlueReflectionR20

/-! The actual norm-two basis vectors define reflections on the original
glued quotient. Their coefficient formula is derived from the proved Gram
matrix and spanning basis; it is not supplied as a root-system model. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairE8ReflectionsR20
open Module TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairE8BasisR20 TypeA4PairGlueReflectionR20

theorem pairingHom_basis (i j : Fin 8) :
    pairingHom (rootBasis i) (rootBasis j) = CartanMatrix.E₈ i j := by
  apply Int.cast_injective (α := ℚ)
  rw [pairingHom_cast, formHom_apply, rootBasis_gram]

theorem basisEquiv_sum (a : Fin 8 → ℤ) :
    basisEquiv a = ∑ j, a j • rootBasis j := by
  have he : rootBasis.equivFun = basisEquiv.symm :=
    Basis.equivFun_ofEquivFun basisEquiv.symm
  calc
    basisEquiv a = rootBasis.equivFun.symm a := by rw [he]; rfl
    _ = ∑ j, a j • rootBasis j := rootBasis.equivFun_symm_apply a

theorem pairingHom_basisEquiv (i : Fin 8) (a : Fin 8 → ℤ) :
    pairingHom (rootBasis i) (basisEquiv a) =
      ∑ j, a j * CartanMatrix.E₈ i j := by
  rw [basisEquiv_sum]
  simp [map_sum, map_zsmul, pairingHom_basis, zsmul_eq_mul]

def simpleReflection (i : Fin 8) : glued ≃ₗ[ℤ] glued :=
  (reflectionEquiv (rootBasis i) (rootBasis_norm i)).toIntLinearEquiv

theorem simpleReflection_apply (i : Fin 8) (x : glued) :
    simpleReflection i x = x - pairingHom (rootBasis i) x • rootBasis i := rfl

theorem simpleReflection_basis (i j : Fin 8) :
    simpleReflection i (rootBasis j) =
      rootBasis j - CartanMatrix.E₈ i j • rootBasis i := by
  rw [simpleReflection_apply, pairingHom_basis]

theorem simpleReflection_coefficients (i : Fin 8) (a : Fin 8 → ℤ) :
    basisEquiv.symm (simpleReflection i (basisEquiv a)) =
      a - (∑ j, a j * CartanMatrix.E₈ i j) • Pi.single i 1 := by
  rw [simpleReflection_apply, pairingHom_basisEquiv, map_sub, map_smul,
    basisEquiv.symm_apply_apply, rootBasis_apply, basisEquiv.symm_apply_apply]

theorem simpleReflection_involutive (i : Fin 8) :
    Function.Involutive (simpleReflection i) :=
  reflection_involutive (rootBasis i) (rootBasis_norm i)

theorem simpleReflection_isometry (i : Fin 8) (x y : glued) :
    pairForm (simpleReflection i x).val (simpleReflection i y).val =
      pairForm x.val y.val :=
  reflection_isometry (rootBasis i) x y (rootBasis_norm i)

end Feit.TypeA4PairE8ReflectionsR20
