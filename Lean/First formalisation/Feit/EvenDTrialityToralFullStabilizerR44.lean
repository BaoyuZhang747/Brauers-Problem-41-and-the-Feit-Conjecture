import Feit.EvenDTrialityToralRawMatchedR44
import Feit.SelectorAutomorphismGeometryR2

/-! Identify the original toral semidirect actor with the FULL character
stabilizer from its literal outer image. The input is the exact outer-image
classification for this same character and generated complement, as in the
A=A3 case; equality of the full acting groups is proved, not assumed.

The existing matched pair, its matrices and its original lower value field
are retained. This does not supply the original cocharacter/radical or raw
normal DL source dictionary, nor assert the outer-image classification for
an unrelated group or character. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDTrialityToralFullStabilizerR44

variable {S : Type} [Group S] (B : Subgroup (MulAut S))

abbrev originalImage : Subgroup (MulAut S) :=
  (conjugationImage (EvenDOriginalAmbientFibreR44.normal B.subtype)).map
    (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv B.subtype).symm).toMonoidHom

private theorem image_eq_range : originalImage B=(SelectorAutomorphismGeometryR2.action B).range := by
  rw [originalImage, ← MonoidHom.range_comp]
  rfl

private theorem outer_inner (s : S) : outerAutomorphismMap S (MulAut.conj s)=1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨s,rfl⟩

theorem inner_le_image : innerAutomorphisms S ≤ originalImage B := by
  rintro _ ⟨s,rfl⟩
  rw [image_eq_range]
  exact ⟨SemidirectProduct.inl s, SelectorAutomorphismGeometryR2.action_inl B s⟩

/-- The inner factor disappears in the actual outer quotient, leaving
precisely the original B image. -/
theorem original_outer_image :
    (originalImage B).map (outerAutomorphismMap S)=B.map (outerAutomorphismMap S) := by
  rw [image_eq_range]
  ext a
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    refine ⟨x.right.val,x.right.property,?_⟩
    rw [SelectorAutomorphismGeometryR2.action_eq,map_mul,outer_inner,one_mul]
  · rintro ⟨b,hb,rfl⟩
    refine ⟨SelectorAutomorphismGeometryR2.action B (SemidirectProduct.inr ⟨b,hb⟩),
      ⟨SemidirectProduct.inr ⟨b,hb⟩,rfl⟩,?_⟩
    rw [SelectorAutomorphismGeometryR2.action_inr]

/-- The A=A3 outer-image classification determines the whole original
ordinary-character stabilizer, since both groups contain all inner maps. -/
theorem original_image_full_stabilizer (chi : OrdinaryIrreducibleCharacter S)
    (houter : B.map (outerAutomorphismMap S)=
      chi.automorphismStabilizer.map (outerAutomorphismMap S)) :
    originalImage B=chi.automorphismStabilizer := by
  have hker : (outerAutomorphismMap S).ker ≤ originalImage B := by
    rw [show (outerAutomorphismMap S).ker=innerAutomorphisms S from QuotientGroup.ker_mk' _]
    exact inner_le_image B
  have h := congrArg (Subgroup.comap (outerAutomorphismMap S))
    ((original_outer_image B).trans houter)
  rw [Subgroup.comap_map_eq_self hker,chi.outer_stabilizer_preimage] at h
  exact h

def fullRealization (chi : OrdinaryIrreducibleCharacter S)
    (houter : B.map (outerAutomorphismMap S)=
      chi.automorphismStabilizer.map (outerAutomorphismMap S))
    (P : CyclotomicMatchedPairRealization S chi (originalImage B)) :
    CyclotomicMatchedPairRealization S chi chi.automorphismStabilizer :=
  P.pair.realizationOfUpperTrace chi chi.automorphismStabilizer P.normalEquiv
    P.upper_affords_prescribed
    (P.action_image.trans (original_image_full_stabilizer B chi houter))

theorem fullRealization_field (chi : OrdinaryIrreducibleCharacter S)
    (houter : B.map (outerAutomorphismMap S)=
      chi.automorphismStabilizer.map (outerAutomorphismMap S))
    (P : CyclotomicMatchedPairRealization S chi (originalImage B)) :
    (fullRealization B chi houter P).pair.alpha.field=P.pair.alpha.field := by
  exact P.pair.realizationOfUpperTrace_alpha_field _ _ _ _ _

end Feit.EvenDTrialityToralFullStabilizerR44
