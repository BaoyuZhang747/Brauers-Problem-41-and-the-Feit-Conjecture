import Feit.TypeA4PairRootParametersR21
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Opposite simple-root parameters on the SAME matrix carrier. Root
negation is proved involutive and fixes the Cartan labels. Its actual
reindexing transports the established root hom, without a compatibility
or group-identification input. The mixed opposite-root laws are separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOppositeRootParametersR21
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21

attribute [local instance] rootFintype

theorem negative_involutive : Function.Involutive negative := by
  intro r
  apply Subtype.ext
  simp only [negative_val, neg_neg]

def rootNegation : Root ≃ Root where
  toFun := negative
  invFun := negative
  left_inv := negative_involutive
  right_inv := negative_involutive

def indexNegation : Index ≃ Index :=
  Equiv.sumCongr (Equiv.refl (Fin 8)) rootNegation

theorem indexNegation_cartan (i : Fin 8) : indexNegation (.inl i) = .inl i := rfl
theorem indexNegation_root (r : Root) : indexNegation (.inr r) = .inr (negative r) := rfl

variable (k : Type*) [CommRing k]

def matrixNegation : Matrix Index Index k ≃ₐ[k] Matrix Index Index k :=
  Matrix.reindexAlgEquiv k k indexNegation

theorem matrixNegation_apply (M : Matrix Index Index k) (a b : Index) :
    matrixNegation k M a b = M (indexNegation.symm a) (indexNegation.symm b) := rfl

def loweringK (i : Fin 8) : Matrix Index Index k := matrixNegation k (raisingK k i)
def dividedLoweringK (i : Fin 8) : Matrix Index Index k := matrixNegation k (dividedSquareK k i)

theorem loweringK_square (i : Fin 8) :
    loweringK k i * loweringK k i = (2 : k) • dividedLoweringK k i := by
  change matrixNegation k (raisingK k i) * matrixNegation k (raisingK k i) =
    (2 : k) • matrixNegation k (dividedSquareK k i)
  rw [← map_mul, raisingK_square, map_smul]

theorem loweringK_dividedLoweringK (i : Fin 8) :
    loweringK k i * dividedLoweringK k i = 0 := by
  change matrixNegation k (raisingK k i) * matrixNegation k (dividedSquareK k i) = 0
  rw [← map_mul, raisingK_dividedSquareK, map_zero]

theorem dividedLoweringK_loweringK (i : Fin 8) :
    dividedLoweringK k i * loweringK k i = 0 := by
  change matrixNegation k (dividedSquareK k i) * matrixNegation k (raisingK k i) = 0
  rw [← map_mul, dividedSquareK_raisingK, map_zero]

theorem dividedLoweringK_square (i : Fin 8) :
    dividedLoweringK k i * dividedLoweringK k i = 0 := by
  change matrixNegation k (dividedSquareK k i) * matrixNegation k (dividedSquareK k i) = 0
  rw [← map_mul, dividedSquareK_square, map_zero]

def unitNegation : (Matrix Index Index k)ˣ ≃* (Matrix Index Index k)ˣ :=
  Units.mapEquiv (matrixNegation k).toRingEquiv.toMulEquiv

def oppositeRootHom (i : Fin 8) : Multiplicative k →* (Matrix Index Index k)ˣ :=
  (unitNegation k).toMonoidHom.comp (rootHom k i)

theorem oppositeRootHom_val (i : Fin 8) (t : k) :
    (oppositeRootHom k i (Multiplicative.ofAdd t)).val =
      1 + t • loweringK k i + t ^ 2 • dividedLoweringK k i := by
  change matrixNegation k ((rootHom k i (Multiplicative.ofAdd t)).val) =
    1 + t • matrixNegation k (raisingK k i) + t ^ 2 • matrixNegation k (dividedSquareK k i)
  rw [rootHom_val, map_add, map_add, map_one, map_smul, map_smul]

theorem oppositeRootHom_inv (i : Fin 8) (t : k) :
    (oppositeRootHom k i (Multiplicative.ofAdd t)).inv =
      1 + (-t) • loweringK k i + (-t) ^ 2 • dividedLoweringK k i := by
  change matrixNegation k ((rootHom k i (Multiplicative.ofAdd t)).inv) =
    1 + (-t) • matrixNegation k (raisingK k i) + (-t) ^ 2 • matrixNegation k (dividedSquareK k i)
  rw [rootHom_inv, map_add, map_add, map_one, map_smul, map_smul]

theorem oppositeRootHom_injective (i : Fin 8) :
    Function.Injective (oppositeRootHom k i) := by
  intro s t h
  apply rootHom_injective k i
  exact (unitNegation k).injective h

end Feit.TypeA4PairOppositeRootParametersR21
