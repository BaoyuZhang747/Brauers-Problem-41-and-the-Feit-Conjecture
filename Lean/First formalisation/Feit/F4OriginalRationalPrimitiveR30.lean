import Feit.F4OriginalRationalSquareExtensionR30
import Feit.RepresentationRangeBaseChangeR19
import Feit.RationalStandardPrimitiveR18

/-! The SAME rational primitive range complexifies to the prescribed original
principal constituent. Combining it with the actual rational square extension
realizes the manuscript's nonstable extension over Q, not merely a character
fixedness assertion. The rational full dictionary is the already stated
QFull/hQFull refinement, with literal original flag action. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalRationalPrimitiveR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open RationalHeckeCornerR2 RationalMatrixBaseChangeR2
open StandardMatrixProductCornerR2 RepresentationRangeCarrierR14

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

def rationalPrimitive (i : ι) :
    IntertwiningMap (normal sigma f hr D) (normal sigma f hr D) :=
  QFull (rationalIdempotent n H.decomposition i (H.coordinate i))

theorem rationalPrimitive_idempotent (i : ι) :
    IsIdempotentElem (rationalPrimitive sigma f hr D n H QFull i) :=
  (rationalIdempotent_idempotent n H.decomposition i (H.coordinate i)).map QFull

def primitiveBaseChangeEquiv (i : ι) :
    Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ)
        (rationalPrimitive sigma f hr D n H QFull i).range.toRepresentation)
      (rationalImage n H.decomposition (complexFlag sigma f hr D)
        H.full i (H.coordinate i)).range.toRepresentation :=
  RepresentationRangeBaseChangeR19.literalEquiv
    (normal sigma f hr D) (complexFlag sigma f hr D) (Representation.Equiv.refl _)
    (rationalPrimitive sigma f hr D n H QFull i)
    (rationalPrimitive_idempotent sigma f hr D n H QFull i)
    (rationalImage n H.decomposition (complexFlag sigma f hr D) H.full i (H.coordinate i))
    (rationalImage_idempotent n H.decomposition (complexFlag sigma f hr D)
      H.full i (H.coordinate i)) (by
        change ((QFull (rationalIdempotent n H.decomposition i (H.coordinate i))).toLinearMap).baseChange ℂ =
          (H.full (1 ⊗ₜ[ℚ] rationalIdempotent n H.decomposition i (H.coordinate i))).toLinearMap
        rw [hQFull, H.full_value]
        rfl)

include hQFull in
theorem exists_original_rational_primitive (chi : Irr (fixed sigma (2 * f)))
    (hchi : Principal sigma f hr D chi) :
    ∃ i, Nonempty (Representation.Equiv chi.realization.representation
      (IntegralReduction.baseChange (k := ℂ)
        (rationalPrimitive sigma f hr D n H QFull i).range.toRepresentation)) := by
  obtain ⟨i, ⟨hi, _⟩, _⟩ :=
    F4OriginalConstituentBlockR30.exists_unique_block sigma f hr D n H chi hchi
  have hi' : Nonempty (Representation.Equiv chi.realization.representation
      (rationalRangeRepresentation n H.decomposition (complexFlag sigma f hr D)
        H.full i (H.coordinate i))) := by
    change Nonempty (Representation.Equiv chi.realization.representation
      (RepresentationIdempotentCornerR2.rangeRepresentation (complexFlag sigma f hr D)
        (rationalImage n H.decomposition (complexFlag sigma f hr D) H.full i (H.coordinate i))))
    rw [← matrixIdempotent_eq_rationalImage n H.decomposition
      (complexFlag sigma f hr D) H.full i (H.coordinate i)]
    exact hi
  exact ⟨i, ⟨(hi'.some.trans (rangeRepresentationEquiv
    (complexFlag sigma f hr D)
    (rationalImage n H.decomposition (complexFlag sigma f hr D) H.full i (H.coordinate i)))).trans
    (primitiveBaseChangeEquiv sigma f hr D n H QFull hQFull i).symm⟩⟩

include hQFull in
theorem exists_original_rational_square_extension
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (chi : Irr (fixed sigma (2 * f))) (hchi : Principal sigma f hr D chi) :
    ∃ i, ∃ R : Representation ℚ
        (CyclicAutomorphismAmbient.Ambient (automorphism sigma (2 * f) hr ^ 2))
        (LinearMap.range (rationalPrimitive sigma f hr D n H QFull i).toLinearMap),
      IsIrreducible R ∧
      (∀ g, R (SemidirectProduct.inl g) =
        (rationalPrimitive sigma f hr D n H QFull i).range.toRepresentation g) ∧
      Nonempty (Representation.Equiv chi.realization.representation
        (IntegralReduction.baseChange (k := ℂ)
          (rationalPrimitive sigma f hr D n H QFull i).range.toRepresentation)) := by
  obtain ⟨i, hi⟩ := exists_original_rational_primitive sigma f hr D n H QFull hQFull chi hchi
  let e := rationalIdempotent n H.decomposition i (H.coordinate i)
  refine ⟨i, F4OriginalRationalSquareExtensionR30.extension
    sigma f hr D n H QFull hQFull horder e, ?_, ?_, hi⟩
  · exact F4OriginalRationalSquareExtensionR30.extension_irreducible
      sigma f hr D n H QFull hQFull horder e
      (RationalStandardPrimitiveR18.rational_primitive n H.decomposition i (H.coordinate i))
  · exact F4OriginalRationalSquareExtensionR30.extension_inl
      sigma f hr D n H QFull hQFull horder e

end Feit.F4OriginalRationalPrimitiveR30
