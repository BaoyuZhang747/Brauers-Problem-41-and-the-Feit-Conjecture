import Feit.F4OriginalSquareActionR30
import Feit.CommutantRangeExtensionR18

/-! The actual rational flag permutation squared restricts to each literal
primitive range of the rational full Hecke action. Its covariance and period
construct the field-subgroup extension over Q, with no realization or
extension supplied. Identification with a prescribed complex constituent is
the subsequent scalar-extension attachment. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalRationalSquareExtensionR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4OriginalSquareActionR30 CyclicAutomorphismAmbient

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

include H QFull hQFull in
theorem square_commutant
    (T : IntertwiningMap (normal sigma f hr D) (normal sigma f hr D)) :
    Commute (exceptionalUnit sigma f hr D ^ 2).val T.toLinearMap := by
  obtain ⟨a, rfl⟩ := QFull.surjective T
  change (exceptionalUnit sigma f hr D ^ 2).val * (QFull a).toLinearMap =
    (QFull a).toLinearMap * (exceptionalUnit sigma f hr D ^ 2).val
  rw [hQFull]
  exact square_rational_commutes sigma f hr D n H a

theorem rational_square_covariance (g : fixed sigma (2 * f)) :
    (exceptionalUnit sigma f hr D ^ 2).val * normal sigma f hr D g *
      (exceptionalUnit sigma f hr D ^ 2).inv =
        normal sigma f hr D ((automorphism sigma (2 * f) hr ^ 2) g) := by
  apply CyclicSquareAmbientR19.square_covariance
  intro x
  exact G2OriginalFlagOperatorsR28.exceptional_normal_conjugation
    sigma f hr D.borel D.exceptional D.exceptional_mk x

theorem rational_square_period
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f) :
    (exceptionalUnit sigma f hr D ^ 2) ^
      orderOf (automorphism sigma (2 * f) hr ^ 2) = 1 := by
  apply CyclicSquareAmbientR19.square_period (automorphism sigma (2 * f) hr)
  rw [horder]
  exact G2OriginalFlagOperatorsR28.exceptional_period
    sigma f hr D.borel D.exceptional D.exceptional_mk

variable (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)

def extension (e : Hecke f) :
    Representation ℚ (Ambient (automorphism sigma (2 * f) hr ^ 2))
      (LinearMap.range (QFull e).toLinearMap) :=
  CommutantRangeExtensionR18.extension (normal sigma f hr D)
    (exceptionalUnit sigma f hr D ^ 2) (square_commutant sigma f hr D n H QFull hQFull)
    (automorphism sigma (2 * f) hr ^ 2) (rational_square_covariance sigma f hr D)
    (rational_square_period sigma f hr D horder) (QFull e)

theorem extension_inl (e : Hecke f) (g : fixed sigma (2 * f)) :
    extension sigma f hr D n H QFull hQFull horder e (SemidirectProduct.inl g) =
      (QFull e).range.toRepresentation g :=
  CommutantRangeExtensionR18.extension_inl (normal sigma f hr D)
    (exceptionalUnit sigma f hr D ^ 2) (square_commutant sigma f hr D n H QFull hQFull)
    (automorphism sigma (2 * f) hr ^ 2) (rational_square_covariance sigma f hr D)
    (rational_square_period sigma f hr D horder) (QFull e) g

theorem extension_generator (e : Hecke f) (x : LinearMap.range (QFull e).toLinearMap) :
    (extension sigma f hr D n H QFull hQFull horder e
      (CyclicAutomorphismRepresentationR14.generatorElement
        (automorphism sigma (2 * f) hr ^ 2)) x : Flag sigma f hr D → ℚ) =
      (exceptionalUnit sigma f hr D ^ 2).val (x : Flag sigma f hr D → ℚ) :=
  CommutantRangeExtensionR18.extension_generator_apply (normal sigma f hr D)
    (exceptionalUnit sigma f hr D ^ 2) (square_commutant sigma f hr D n H QFull hQFull)
    (automorphism sigma (2 * f) hr ^ 2) (rational_square_covariance sigma f hr D)
    (rational_square_period sigma f hr D horder) (QFull e) x

theorem extension_irreducible (e : Hecke f) (he : PrimitiveIdempotentR2.IsPrimitive e) :
    IsIrreducible (extension sigma f hr D n H QFull hQFull horder e) :=
  CommutantRangeExtensionR18.primitive_extension_irreducible (normal sigma f hr D)
    (exceptionalUnit sigma f hr D ^ 2) (square_commutant sigma f hr D n H QFull hQFull)
    (automorphism sigma (2 * f) hr ^ 2) (rational_square_covariance sigma f hr D)
    (rational_square_period sigma f hr D horder) QFull.toRingEquiv e he

end Feit.F4OriginalRationalSquareExtensionR30
