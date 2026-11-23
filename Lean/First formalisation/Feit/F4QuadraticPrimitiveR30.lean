import Feit.F4RationalFullActionR30
import Feit.F4OriginalRationalPrimitiveR30
import Feit.IntegralReductionTower

/-! The same rational primitive range over Q(sqrt2), with its literal
complexification identified by the native tensor tower. No realization
or field-of-values-to-realization implication is assumed. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4QuadraticPrimitiveR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4RationalFullActionR30 F4OriginalRationalPrimitiveR30
open RationalHeckeCornerR2 RationalMatrixBaseChangeR2

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

def quadraticPrimitive (i : ι) :=
  rationalImage n H.decomposition
    (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
    (full sigma f hr D QFull quadraticField) i (H.coordinate i)

def fromRational (i : ι) :
    Representation.Equiv
      (IntegralReduction.baseChange (k := quadraticField)
        (rationalPrimitive sigma f hr D n H QFull i).range.toRepresentation)
      (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation :=
  RepresentationRangeBaseChangeR19.literalEquiv (normal sigma f hr D)
    (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
    (Representation.Equiv.refl _)
    (rationalPrimitive sigma f hr D n H QFull i)
    (rationalPrimitive_idempotent sigma f hr D n H QFull i)
    (quadraticPrimitive sigma f hr D n H QFull i)
    (rationalImage_idempotent n H.decomposition
      (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
      (full sigma f hr D QFull quadraticField) i (H.coordinate i)) (by
        change ((QFull (rationalIdempotent n H.decomposition i (H.coordinate i))).toLinearMap).baseChange quadraticField =
          (full sigma f hr D QFull quadraticField
            (1 ⊗ₜ[ℚ] rationalIdempotent n H.decomposition i (H.coordinate i))).toLinearMap
        rw [hQFull, full_one_tmul sigma f hr D QFull hQFull quadraticField]
        rfl)

def toComplex (i : ι) :
    Representation.Equiv
      (IntegralReduction.baseChange (O := quadraticField) (k := ℂ)
        (M := LinearMap.range (quadraticPrimitive sigma f hr D n H QFull i).toLinearMap)
        (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation)
      (rationalImage n H.decomposition (complexFlag sigma f hr D)
        H.full i (H.coordinate i)).range.toRepresentation :=
  (IntegralReduction.baseChangeEquiv (F := ℂ)
    (fromRational sigma f hr D n H QFull hQFull i).symm).trans
      ((IntegralReduction.baseChangeTowerEquiv
        (rationalPrimitive sigma f hr D n H QFull i).range.toRepresentation).trans
          (primitiveBaseChangeEquiv sigma f hr D n H QFull hQFull i))

end Feit.F4QuadraticPrimitiveR30
