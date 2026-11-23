import Feit.TypeA4PairIntegralRootMatricesR21
import Feit.DividedQuadraticRootUnitsR21

/-! Actual injective simple-root parameter maps over any commutative ring.
The integer matrix identities supply every hypothesis of the polynomial
unit construction. The exceptional matrix entry recovers the parameter;
no finite-group comparison or opposite-root relation is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootParametersR21
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def matrixMap : IntegralMatrix →+* Matrix Index Index k :=
  (Int.castRingHom k).mapMatrix

def raisingK (i : Fin 8) : Matrix Index Index k := matrixMap k (raising i)

def dividedSquareK (i : Fin 8) : Matrix Index Index k := matrixMap k (dividedSquare i)

theorem raisingK_square (i : Fin 8) :
    raisingK k i * raisingK k i = (2 : k) • dividedSquareK k i := by
  change matrixMap k (raising i) * matrixMap k (raising i) = _
  rw [← map_mul, raising_square, map_zsmul]
  simp only [two_smul, dividedSquareK]

theorem raisingK_dividedSquareK (i : Fin 8) :
    raisingK k i * dividedSquareK k i = 0 := by
  change matrixMap k (raising i) * matrixMap k (dividedSquare i) = 0
  rw [← map_mul, raising_dividedSquare, map_zero]

theorem dividedSquareK_raisingK (i : Fin 8) :
    dividedSquareK k i * raisingK k i = 0 := by
  change matrixMap k (dividedSquare i) * matrixMap k (raising i) = 0
  rw [← map_mul, dividedSquare_raising, map_zero]

theorem dividedSquareK_square (i : Fin 8) :
    dividedSquareK k i * dividedSquareK k i = 0 := by
  change matrixMap k (dividedSquare i) * matrixMap k (dividedSquare i) = 0
  rw [← map_mul, dividedSquare_square, map_zero]

theorem raisingK_exceptional (i : Fin 8) :
    raisingK k i (.inl i) (.inr (negative (basisRoot i))) = 1 := by
  change (Int.castRingHom k) (raising i (.inl i) (.inr (negative (basisRoot i)))) = 1
  rw [raising_exceptional, map_one]

theorem dividedSquareK_exceptional (i : Fin 8) :
    dividedSquareK k i (.inl i) (.inr (negative (basisRoot i))) = 0 := by
  change (Int.castRingHom k) 0 = 0
  exact map_zero _

def rootHom (i : Fin 8) : Multiplicative k →* (Matrix Index Index k)ˣ :=
  DividedQuadraticRootUnitsR21.hom (raisingK k i) (dividedSquareK k i)
    (raisingK_square k i) (raisingK_dividedSquareK k i)
    (dividedSquareK_raisingK k i) (dividedSquareK_square k i)

theorem rootHom_val (i : Fin 8) (t : k) :
    (rootHom k i (Multiplicative.ofAdd t)).val =
      1 + t • raisingK k i + t ^ 2 • dividedSquareK k i := rfl

theorem rootHom_inv (i : Fin 8) (t : k) :
    (rootHom k i (Multiplicative.ofAdd t)).inv =
      1 + (-t) • raisingK k i + (-t) ^ 2 • dividedSquareK k i := rfl

theorem rootHom_entry (i : Fin 8) (t : k) :
    (rootHom k i (Multiplicative.ofAdd t)).val
      (.inl i) (.inr (negative (basisRoot i))) = t := by
  rw [rootHom_val]
  simp [Matrix.add_apply, Matrix.smul_apply, raisingK_exceptional,
    dividedSquareK_exceptional]

theorem rootHom_injective (i : Fin 8) : Function.Injective (rootHom k i) := by
  intro s t h
  have he := congrArg (fun u : (Matrix Index Index k)ˣ =>
    u.val (.inl i) (.inr (negative (basisRoot i)))) h
  change (rootHom k i (Multiplicative.ofAdd s.toAdd)).val
    (.inl i) (.inr (negative (basisRoot i))) =
    (rootHom k i (Multiplicative.ofAdd t.toAdd)).val
      (.inl i) (.inr (negative (basisRoot i))) at he
  rw [rootHom_entry, rootHom_entry] at he
  exact congrArg Multiplicative.ofAdd he

end Feit.TypeA4PairRootParametersR21
