import Feit.OrdinaryFixedRealizationR2

/-! A prescribed quotient character gives one simultaneous coefficient return
on the fixed original models. No matched-pair geometry is assumed here. -/

noncomputable section
namespace Feit.QuotientCharacterCommonReturnR11

/-- Cyclotomic lifting preserves composition of actual linear characters. -/
theorem closure_comp {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (a : H →* ℂˣ) (f : G →* H) :
    LinearCharacterGalois.closure (a.comp f) =
      (LinearCharacterGalois.closure a).comp f := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply Subtype.ext
  simp only [MonoidHom.comp_apply, LinearCharacterGalois.closure_coe]

variable {A : Type*} [Group A] [Finite A]
  (S U : Subgroup A) [S.Normal] (X : Irr A) (Y : Irr U)
  (hA : BrauerRealisationInput A) (hU : BrauerRealisationInput U)

/-- Both intertwiners act on models fixed before the coefficient automorphism.
The returned quotient character is exactly the lift of the prescribed one. -/
theorem exists_common_return
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : A ⧸ S →* ℂˣ)
    (hX : Irr.galoisConjugate hA σ X =
      X.twist (a.comp (QuotientGroup.mk' S)))
    (hY : Irr.galoisConjugate hU σ Y =
      Y.twist (a.comp ((QuotientGroup.mk' S).comp U.subtype))) :
    ∃ Q : CyclotomicCommonReturn S U
        (hA.realise X.realization).representation
        (hU.realise Y.realization).representation σ,
      Q.returnCharacter = LinearCharacterGalois.closure a := by
  have hX' : Irr.galoisConjugate hA σ (Irr.ofOrdinary X.realization) =
      (Irr.ofOrdinary X.realization).twist (a.comp (QuotientGroup.mk' S)) := by
    simpa only [Irr.ofOrdinary_realization] using hX
  have hY' : Irr.galoisConjugate hU σ (Irr.ofOrdinary Y.realization) =
      (Irr.ofOrdinary Y.realization).twist
        (a.comp ((QuotientGroup.mk' S).comp U.subtype)) := by
    simpa only [Irr.ofOrdinary_realization] using hY
  obtain ⟨T, hT⟩ := OrdinaryFixedRealizationR2.matrix_return X.realization hA σ
    (a.comp (QuotientGroup.mk' S)) hX'
  obtain ⟨V, hV⟩ := OrdinaryFixedRealizationR2.matrix_return Y.realization hU σ
    (a.comp ((QuotientGroup.mk' S).comp U.subtype)) hY'
  refine ⟨{
    returnCharacter := LinearCharacterGalois.closure a
    upperConjugator := T
    lowerConjugator := V
    upper_return := ?_
    lower_return := ?_
  }, rfl⟩
  · intro g
    simpa only [closure_comp, MonoidHom.comp_apply] using hT g
  · intro u
    simpa only [closure_comp, MonoidHom.comp_apply, Subgroup.subtype_apply] using hV u

end Feit.QuotientCharacterCommonReturnR11
