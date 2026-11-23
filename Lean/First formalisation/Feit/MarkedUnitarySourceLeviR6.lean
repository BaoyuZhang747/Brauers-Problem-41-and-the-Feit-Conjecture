import Feit.MarkedUnitarySourceCoordinatesR6
import Feit.MarkedUnitaryOriginalPacketR6
import Feit.MarkedUnitarySpecialKernelR6

/-! The genuine paired determinant-one Levi and its split projection in
the original standard SU. The actual Hermitian change of coordinates and
source-rank equality are retained in the embedding formula. -/

noncomputable section
namespace Feit.MarkedUnitarySourceLeviR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryDeterminantR6 MarkedUnitarySpecialProjectionR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryStandardLowerProjectionR6
open MarkedUnitaryStandardInflationPacketsR6 MarkedUnitaryOriginalPacketR6
open MarkedUnitarySourceCoordinatesR6 MarkedUnitarySpecialKernelR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v n : ℕ) (hsize : 2*l+v=n)

def kernelSection : leviSpecial F K hquad l v →* standardLower F K hquad l v :=
  ((standardToFlag F K hquad l v).symm.toMonoidHom.comp
    ((parabolicSpecial F K hquad l v).subtype.comp
      (specialLeviInclusion F K hquad l v))).codRestrict _ (fun t => by
        apply (standardLower_mem_iff F K hquad l v _).mpr
        change standardToFlag F K hquad l v ((standardToFlag F K hquad l v).symm
          (specialLeviInclusion F K hquad l v t).val) ∈ parabolicSpecial F K hquad l v
        rw [MulEquiv.apply_symm_apply]
        exact (specialLeviInclusion F K hquad l v t).property)

@[simp] theorem kernelSection_val (t : leviSpecial F K hquad l v) :
    (kernelSection F K hquad l v t).val=(standardToFlag F K hquad l v).symm
      (specialLeviInclusion F K hquad l v t).val := rfl

theorem kernelSection_toGU (t : leviSpecial F K hquad l v) :
    (kernelSection F K hquad l v t).val.val=standardEquiv F K hquad l v
      (MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v t.val) := by
  rw [kernelSection_val,standardToFlag_symm_val]
  rfl

@[simp] theorem lowerProjection_kernelSection (t : leviSpecial F K hquad l v) :
    lowerProjection F K hquad l v (kernelSection F K hquad l v t)=t := by
  apply Subtype.ext
  change MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v
    (standardToFlag F K hquad l v ((standardToFlag F K hquad l v).symm
      (specialLeviInclusion F K hquad l v t).val))=t.val
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Subtype.val (specialProjection_inclusion F K hquad l v t)

def sourceProjection : sourceParabolic F K hquad l v n hsize →* leviSpecial F K hquad l v :=
  (lowerProjection F K hquad l v).comp ((originalEquiv F K hquad l v).toMonoidHom.comp
    (MarkedUnitarySourceCoordinatesR6.parabolicEquiv F K hquad l v n hsize).symm.toMonoidHom)

def sourceSection : leviSpecial F K hquad l v →* sourceParabolic F K hquad l v n hsize :=
  (MarkedUnitarySourceCoordinatesR6.parabolicEquiv F K hquad l v n hsize).toMonoidHom.comp
    ((originalEquiv F K hquad l v).symm.toMonoidHom.comp (kernelSection F K hquad l v))

@[simp] theorem sourceProjection_sourceSection (t : leviSpecial F K hquad l v) :
    sourceProjection F K hquad l v n hsize (sourceSection F K hquad l v n hsize t)=t := by
  simp only [sourceProjection,sourceSection,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply,lowerProjection_kernelSection]

theorem sourceProjection_surjective : Function.Surjective (sourceProjection F K hquad l v n hsize) :=
  fun t => ⟨sourceSection F K hquad l v n hsize t,sourceProjection_sourceSection F K hquad l v n hsize t⟩

def sourceEmbedding : leviSpecial F K hquad l v →* standardSU F K hquad n :=
  (sourceParabolic F K hquad l v n hsize).subtype.comp (sourceSection F K hquad l v n hsize)

theorem sourceEmbedding_toGU (t : leviSpecial F K hquad l v) :
    toGU F K hquad n (sourceEmbedding F K hquad l v n hsize t)=
      MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad hsize
        (standardEquiv F K hquad l v
          (MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v t.val)) := by
  change toGU F K hquad n (MarkedUnitarySourceCoordinatesR6.specialEquiv F K hquad l v n hsize
    ((originalEquiv F K hquad l v).symm (kernelSection F K hquad l v t)).val)=_
  rw [← MarkedUnitarySourceCoordinatesR6.inclusion_square]
  apply congrArg
  have he := originalEquiv_val F K hquad l v
    ((originalEquiv F K hquad l v).symm (kernelSection F K hquad l v t))
  rw [MulEquiv.apply_symm_apply] at he
  exact he.symm.trans (kernelSection_toGU F K hquad l v t)

theorem sourceEmbedding_special (t : leviSpecial F K hquad l v) :
    sourceEmbedding F K hquad l v n hsize t=
      MarkedUnitarySourceCoordinatesR6.specialEquiv F K hquad l v n hsize
        (MarkedUnitaryDeterminantR6.specialEquiv F K hquad l v (leviToSpecial F K hquad l v t)) := by
  apply Subtype.ext
  have he := sourceEmbedding_toGU F K hquad l v n hsize t
  have hs := MarkedUnitarySourceCoordinatesR6.inclusion_square F K hquad l v n hsize
    (MarkedUnitaryDeterminantR6.specialEquiv F K hquad l v (leviToSpecial F K hquad l v t))
  exact congrArg (fun g : standardGU F K hquad n => g.val) (he.trans hs)

theorem sourceEmbedding_injective : Function.Injective (sourceEmbedding F K hquad l v n hsize) := by
  intro t u he
  have hs : sourceSection F K hquad l v n hsize t=sourceSection F K hquad l v n hsize u := Subtype.ext he
  have hp := congrArg (sourceProjection F K hquad l v n hsize) hs
  simpa only [sourceProjection_sourceSection] using hp

def sourceLevi : Subgroup (standardSU F K hquad n) :=
  (sourceEmbedding F K hquad l v n hsize).range

theorem sourceLevi_le : sourceLevi F K hquad l v n hsize≤sourceParabolic F K hquad l v n hsize := by
  rintro x ⟨t,rfl⟩
  exact (sourceSection F K hquad l v n hsize t).property

theorem sourceLevi_eq_map : sourceLevi F K hquad l v n hsize=
    ((unitaryLevi F K hquad l v).comap (specialAmbientInclusion F K hquad l v)).map
      ((MarkedUnitarySourceCoordinatesR6.specialEquiv F K hquad l v n hsize).toMonoidHom.comp
        (MarkedUnitaryDeterminantR6.specialEquiv F K hquad l v).toMonoidHom) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨leviToSpecial F K hquad l v t,?_,(sourceEmbedding_special F K hquad l v n hsize t).symm⟩
    exact t.val.property
  · rintro ⟨y,hy,rfl⟩
    have hr : y∈(leviToSpecial F K hquad l v).range := by
      rw [leviToSpecial_range]
      exact hy
    obtain ⟨t,rfl⟩ := hr
    exact ⟨t,sourceEmbedding_special F K hquad l v n hsize t⟩

end Feit.MarkedUnitarySourceLeviR6
