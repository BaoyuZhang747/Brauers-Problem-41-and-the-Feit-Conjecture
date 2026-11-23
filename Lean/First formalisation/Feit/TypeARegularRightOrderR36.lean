import Feit.StandardLinearRegularPreferredR8
import Feit.UnitaryRegularRightArithmeticR8

/-! The full right coordinate of the SAME regular generator has the order
of its original character-stabilizer image. The retained generator equality
is consumed literally; no field quotient or new generator is selected. -/
noncomputable section
namespace Feit.TypeARegularRightOrderR36
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

/-- Transfer the actual linear outer-generator order to its full right coordinate. -/
theorem linear_right_order
    (F : Type) [Field F] [Finite F] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
    [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
    [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
    (hn : 3 ≤ n) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (x : StandardLinearRegularExtensionR8.Extension F n p)
    (hgen : StandardLinearStabilizerImageR7.image F (Fin n) chi =
      Subgroup.zpowers (StandardLinearStabilizerImageR7.projection F (Fin n)
        (StandardLinearRegularExtensionR8.action F n p x))) :
    orderOf (StandardLinearRegularPreferredR8.right F n p x) =
      Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi) := by
  have hcompat : StandardLinearStabilizerImageR7.projection F (Fin n)
      (StandardLinearRegularExtensionR8.action F n p x) =
        StandardLinearGraphFieldOuterR7.outerHom F (Fin n) p
          (StandardLinearRegularPreferredR8.right F n p x) := by
    change StandardLinearStabilizerImageR7.projection F (Fin n)
      (LinearMatrixConjugationR3.specialLinear x.left *
        StandardLinearGraphFieldOuterR7.productAction F (Fin n) p x.right) =
      StandardLinearStabilizerImageR7.projection F (Fin n)
        (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p x.right)
    rw [map_mul, StandardLinearStabilizerImageR7.conjugation_projection, one_mul]
  rw [hgen, Nat.card_zpowers, hcompat,
    orderOf_injective (StandardLinearGraphFieldOuterR7.outerHom F (Fin n) p)
      (StandardLinearGraphFieldOuterR7.outerHom_injective F (Fin n) p hKL
        (by simpa using hn))]

/-- Transfer the actual unitary outer-generator order to its full right coordinate. -/
theorem unitary_right_order
    (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
    [Group.IsPerfect (standardSU F K hquad n)]
    [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
    (hn : 3 ≤ n) (chi : Irr (standardSU F K hquad n))
    (x : StandardUnitaryRegularExtensionR8.Extension F K hquad n p)
    (hgen : StandardUnitaryStabilizerImageR7.image F K hquad n chi =
      Subgroup.zpowers (SourceUnitaryActionOuterR7.projection F K hquad n
        (StandardUnitaryRegularExtensionR8.action F K hquad n p x))) :
    orderOf (UnitaryRegularRightArithmeticR8.rightHom F K hquad n p x) =
      Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi) := by
  have hcompat : SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardUnitaryRegularExtensionR8.action F K hquad n p x) =
        StandardUnitaryCyclicOuterR7.coefficientHom F K hquad n p
          (UnitaryRegularRightArithmeticR8.rightHom F K hquad n p x) := by
    change SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n x.left *
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n
          x.right.toRingEquiv) =
      SourceUnitaryActionOuterR7.projection F K hquad n
        (StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n
          x.right.toRingEquiv)
    rw [map_mul, SourceUnitaryActionOuterR7.conjugation_projection, one_mul]
  rw [hgen, Nat.card_zpowers, hcompat,
    orderOf_injective (StandardUnitaryCyclicOuterR7.coefficientHom F K hquad n p)
      (StandardUnitaryCyclicOuterR7.coefficientHom_injective F K hquad n p hKL hn)]

end Feit.TypeARegularRightOrderR36
