import Feit.G2OriginalPrincipalInterfacesR28

/-! Rational character fields of the SAME six original principal characters.
The actual scalar and two-dimensional Hecke multiplicity ranges are rational
representations. Their prescribed original characters therefore have rational
values by trace under scalar extension. No new background input is used. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.G2OriginalPrincipalRationalFieldsR28
open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalPrincipalInterfacesR28
open Feit.G2PrincipalSimpleExhaustionR27

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (R : PrimitiveRecognition sigma f hr D hq)

/-- Every prescribed principal-series label has the rational character field. -/
theorem principal_character_field_eq_bot (l : Label) : (R.character l).field = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply characterField_le_iff.mpr
  intro g
  cases l with
  | inl p =>
    obtain ⟨a, b⟩ := p
    rw [← congrFun (R.scalar_character a b) g]
    change LinearMap.trace ℂ (ℂ ⊗[ℚ] ScalarSpace sigma f hr D hq a b)
      ((G2PrincipalScalarExtensionR28.normalRepresentation ((3 : ℚ) ^ f) hq D.hecke
        (normal sigma f hr D) (normal_hecke sigma f hr D) a b g).baseChange ℂ) ∈
      (⊥ : IntermediateField ℚ ℂ)
    rw [LinearMap.trace_baseChange]
    exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _
  | inr b =>
    rw [← congrFun (R.two_character b) g]
    change LinearMap.trace ℂ
      (ℂ ⊗[ℚ] G2PrincipalBlockMultiplicityR27.MultiplicitySpace
        ((3 : ℚ) ^ f) hq D.hecke b)
      ((G2PrincipalMultiplicityGroupActionR27.multiplicityRepresentation
        ((3 : ℚ) ^ f) D.hecke (normal sigma f hr D)
        (normal_hecke sigma f hr D) hq b g).baseChange ℂ) ∈
      (⊥ : IntermediateField ℚ ℂ)
    rw [LinearMap.trace_baseChange]
    exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _

include R in
/-- The recognition exhausts the actual principal series, so the same result
holds without selecting a label in advance. -/
theorem principal_field_eq_bot (chi : Irr (fixed sigma (2 * f)))
    (hc : Principal sigma f hr D chi) : chi.field = ⊥ := by
  obtain ⟨l, hl⟩ := (R.principal_iff chi).mp hc
  rw [← hl]
  exact principal_character_field_eq_bot sigma f hr D hq R l

include R in
theorem principal_field_le (chi : Irr (fixed sigma (2 * f)))
    (hc : Principal sigma f hr D chi) (K : IntermediateField ℚ ℂ) : chi.field ≤ K := by
  rw [principal_field_eq_bot sigma f hr D hq R chi hc]
  exact bot_le

end Feit.G2OriginalPrincipalRationalFieldsR28
