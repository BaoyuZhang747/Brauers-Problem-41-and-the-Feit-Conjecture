import Feit.FiniteGreenMatrixValuesR3
import Feit.CenteredStandardSpecialUnitaryR3
import Feit.CharacterTypes

/-! Rationality and literal determinant-one restriction of the constructed
finite Green value functions. The functions are already actual rational
coefficients of the normalized Hall--Littlewood basis. An actual irreducible
character is used only with its explicit pointwise value equality. No
irreducible-character existence, irreducibility of restriction, rationality,
or staircase statement is assumed or asserted as a published input here. -/

noncomputable section
universe u v w t
namespace Feit.FiniteGreenRationalRestrictionR3
open FiniteGreenMatrixValuesR3 PartitionJordanStringsR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open NilpotentJordanBasisInputR3

/-- The existing actual generated-field criterion applied to rational values. -/
theorem field_eq_bot_of_values {G : Type*} [Group G] (χ : Irr G) (q : G → ℚ)
    (hχ : ∀ g, χ g = (q g : ℂ)) : χ.field = ⊥ := by
  apply le_antisymm _ bot_le
  apply characterField_le_iff.mpr
  intro g
  rw [hχ g]
  exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem (q g)

/-- Any actual irreducible restriction has rational field once the ambient
values are identified with the concrete rational formula. Restriction
irreducibility itself is not inferred from rationality. -/
theorem restriction_field_eq_bot_of_values {G H : Type*} [Group G] [Group H]
    (j : H →* G) (ρ : Irr G) (χ : Irr H) (q : G → ℚ)
    (hρ : ∀ g, ρ g = (q g : ℂ)) (hχ : ∀ g, χ g = ρ (j g)) : χ.field = ⊥ :=
  field_eq_bot_of_values χ (q ∘ j) (fun g => (hχ g).trans (hρ (j g)))

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

/-- Literal restriction along the actual determinant-one inclusion. -/
def specialLinearValue (lam : PartitionOf (Fintype.card I))
    (g : Matrix.SpecialLinearGroup I F) : ℚ :=
  linearValue h hb F L hJordan lam (Matrix.SpecialLinearGroup.toGL g)

theorem specialLinearValue_conjugate (lam : PartitionOf (Fintype.card I))
    (c g : Matrix.SpecialLinearGroup I F) :
    specialLinearValue h hb F L hJordan lam (c*g*c⁻¹) =
      specialLinearValue h hb F L hJordan lam g := by
  simpa only [specialLinearValue, map_mul, map_inv] using
    linearValue_conjugate h hb F L hJordan lam
      (Matrix.SpecialLinearGroup.toGL c) (Matrix.SpecialLinearGroup.toGL g)

theorem linear_field (lam : PartitionOf (Fintype.card I)) (χ : Irr (Matrix I I F)ˣ)
    (hχ : ∀ g, χ g = (linearValue h hb F L hJordan lam g : ℂ)) : χ.field = ⊥ :=
  field_eq_bot_of_values χ _ hχ

theorem specialLinear_field (lam : PartitionOf (Fintype.card I))
    (χ : Irr (Matrix.SpecialLinearGroup I F))
    (hχ : ∀ g, χ g = (specialLinearValue h hb F L hJordan lam g : ℂ)) : χ.field = ⊥ :=
  field_eq_bot_of_values χ _ hχ

theorem specialLinear_field_of_restriction (lam : PartitionOf (Fintype.card I))
    (ρ : Irr (Matrix I I F)ˣ) (χ : Irr (Matrix.SpecialLinearGroup I F))
    (hρ : ∀ g, ρ g = (linearValue h hb F L hJordan lam g : ℂ))
    (hχ : ∀ g, χ g = ρ (Matrix.SpecialLinearGroup.toGL g)) : χ.field = ⊥ :=
  restriction_field_eq_bot_of_values Matrix.SpecialLinearGroup.toGL ρ χ _ hρ hχ

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ)

/-- Literal restriction on the common identity-Gram standard SU(n). -/
def specialUnitaryValue (lam : PartitionOf n) (g : standardSU F K hquad n) : ℚ :=
  unitaryValue h hb F K L hquad e hJordan n lam (toGU F K hquad n g)

theorem specialUnitaryValue_conjugate (lam : PartitionOf n) (c g : standardSU F K hquad n) :
    specialUnitaryValue h hb F K L hquad e hJordan n lam (c*g*c⁻¹) =
      specialUnitaryValue h hb F K L hquad e hJordan n lam g := by
  simpa only [specialUnitaryValue, map_mul, map_inv] using
    unitaryValue_conjugate h hb F K L hquad e hJordan n lam
      (toGU F K hquad n c) (toGU F K hquad n g)

theorem unitary_field (lam : PartitionOf n) (χ : Irr (standardGU F K hquad n))
    (hχ : ∀ g, χ g = (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ)) :
    χ.field = ⊥ := field_eq_bot_of_values χ _ hχ

theorem specialUnitary_field (lam : PartitionOf n) (χ : Irr (standardSU F K hquad n))
    (hχ : ∀ g, χ g = (specialUnitaryValue h hb F K L hquad e hJordan n lam g : ℂ)) :
    χ.field = ⊥ := field_eq_bot_of_values χ _ hχ

theorem specialUnitary_field_of_restriction (lam : PartitionOf n)
    (ρ : Irr (standardGU F K hquad n)) (χ : Irr (standardSU F K hquad n))
    (hρ : ∀ g, ρ g = (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ))
    (hχ : ∀ g, χ g = ρ (toGU F K hquad n g)) : χ.field = ⊥ :=
  restriction_field_eq_bot_of_values (toGU F K hquad n) ρ χ _ hρ hχ

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The signed source coordinates use the already constructed genuine
Hermitian isometry, with the same determinant-one inclusion on both sides. -/
theorem specialUnitaryValue_signed (lam : PartitionOf (∑ s, lengths s))
    (g : CenteredUnitaryTransvectionsR3.specialUnitarySubgroup F K hquad lengths) :
    specialUnitaryValue h hb F K L hquad e hJordan _ lam
        (standardSpecialUnitaryEquiv F K hquad lengths g) =
      unitaryValue h hb F K L hquad e hJordan _ lam
        (standardUnitaryEquiv F K hquad lengths (sourceToGU F K hquad lengths g)) := rfl

end Unitary
end Feit.FiniteGreenRationalRestrictionR3
