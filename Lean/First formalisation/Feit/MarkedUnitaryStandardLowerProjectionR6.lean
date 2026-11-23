import Feit.MarkedUnitaryRetainedLiftR6

/-! Exact image of the original determinant-one subgroup under the transported
standard unitary parabolic projection. No image or surjectivity premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryStandardLowerProjectionR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryDeterminantR6
open MarkedUnitarySpecialProjectionR6 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryRetainedLiftR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem standardToFlag_symm_val (u : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    ((standardToFlag F K hquad l v).symm u).val=
      standardEquiv F K hquad l v ⟨u.val,u.property.2⟩ := rfl

theorem standardLower_mem_iff (g : standardParabolic F K hquad l v) :
    g∈(toGU F K hquad (2*l+v)).range.subgroupOf (standardParabolic F K hquad l v) ↔
      standardToFlag F K hquad l v g∈parabolicSpecial F K hquad l v := by
  obtain ⟨u,rfl⟩ := (standardToFlag F K hquad l v).symm.surjective g
  change ((standardToFlag F K hquad l v).symm u).val∈(toGU F K hquad (2*l+v)).range ↔ _
  rw [standardToFlag_symm_val,MulEquiv.apply_symm_apply,mem_parabolicSpecial_iff]
  have hk : (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*l+v)).ker=
      (toGU F K hquad (2*l+v)).range :=
    StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)
  rw [← hk]
  change StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*l+v)
    (standardEquiv F K hquad l v ⟨u.val,u.property.2⟩)=1 ↔ _
  rw [Subtype.ext_iff,Units.ext_iff]
  change (standardEquiv F K hquad l v ⟨u.val,u.property.2⟩).val.val.det=1 ↔ _
  rw [standardEquiv_det]

theorem standardLower_image :
    ((toGU F K hquad (2*l+v)).range.subgroupOf (standardParabolic F K hquad l v)).map
      (standardProjection F K hquad l v)=leviSpecial F K hquad l v := by
  ext t
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hu := (standardLower_mem_iff F K hquad l v g).mp hg
    exact (specialProjection F K hquad l v ⟨standardToFlag F K hquad l v g,hu⟩).property
  · intro ht
    obtain ⟨u,hu⟩ := specialProjection_surjective F K hquad l v ⟨t,ht⟩
    refine ⟨(standardToFlag F K hquad l v).symm u.val,?_,?_⟩
    · apply (standardLower_mem_iff F K hquad l v _).mpr
      rw [MulEquiv.apply_symm_apply]
      exact u.property
    · change MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v
        (standardToFlag F K hquad l v ((standardToFlag F K hquad l v).symm u.val))=t
      rw [MulEquiv.apply_symm_apply]
      exact congrArg Subtype.val hu

end Feit.MarkedUnitaryStandardLowerProjectionR6
