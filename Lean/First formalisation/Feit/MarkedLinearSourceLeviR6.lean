import Feit.MarkedLinearSourceCoordinatesR6
import Feit.MarkedLinearOriginalPacketR6

/-! The genuine determinant-one marked Levi in the original standard SL.
The source parabolic projection has the literal block-diagonal section,
and the resulting Levi image lies inside the same source parabolic. -/

noncomputable section
namespace Feit.MarkedLinearSourceLeviR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearSourceCoordinatesR6
open MarkedLinearInflationPacketsR6 MarkedLinearOriginalPacketR6

variable (K : Type) [Field K] [Finite K] (l v n : ℕ) (hsize : 2*l+v=n)

def kernelSection : MarkedLinearInflationPacketsR6.leviSpecial K l v →*
    parabolicSpecial K l v :=
  ((leviInclusion K l v).comp
    (MarkedLinearInflationPacketsR6.leviSpecial K l v).subtype).codRestrict _
      (fun t => t.property)

@[simp] theorem kernelSection_val (t : MarkedLinearInflationPacketsR6.leviSpecial K l v) :
    (kernelSection K l v t).val=leviInclusion K l v t.val := rfl

@[simp] theorem specialProjection_kernelSection
    (t : MarkedLinearInflationPacketsR6.leviSpecial K l v) :
    specialProjection K l v (kernelSection K l v t)=t := by
  apply Subtype.ext
  exact leviProjection_inclusion K l v t.val

def sourceProjection : sourceParabolic K l v n hsize →*
    MarkedLinearInflationPacketsR6.leviSpecial K l v :=
  (specialProjection K l v).comp ((originalEquiv K l v).toMonoidHom.comp
    (MarkedLinearSourceCoordinatesR6.parabolicEquiv K l v n hsize).symm.toMonoidHom)

def sourceSection : MarkedLinearInflationPacketsR6.leviSpecial K l v →*
    sourceParabolic K l v n hsize :=
  (MarkedLinearSourceCoordinatesR6.parabolicEquiv K l v n hsize).toMonoidHom.comp
    ((originalEquiv K l v).symm.toMonoidHom.comp (kernelSection K l v))

@[simp] theorem sourceProjection_sourceSection
    (t : MarkedLinearInflationPacketsR6.leviSpecial K l v) :
    sourceProjection K l v n hsize (sourceSection K l v n hsize t)=t := by
  simp only [sourceProjection,sourceSection,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply,specialProjection_kernelSection]

theorem sourceProjection_surjective : Function.Surjective (sourceProjection K l v n hsize) :=
  fun t => ⟨sourceSection K l v n hsize t,sourceProjection_sourceSection K l v n hsize t⟩

def sourceEmbedding : MarkedLinearInflationPacketsR6.leviSpecial K l v →*
    Matrix.SpecialLinearGroup (Fin n) K :=
  (sourceParabolic K l v n hsize).subtype.comp (sourceSection K l v n hsize)

theorem sourceEmbedding_toGL (t : MarkedLinearInflationPacketsR6.leviSpecial K l v) :
    Matrix.SpecialLinearGroup.toGL (sourceEmbedding K l v n hsize t)=
      MarkedLinearStandardProjectionR6.ambientEquiv K l v n hsize t.val.val := by
  change Matrix.SpecialLinearGroup.toGL (specialEquiv K l v n hsize
    ((originalEquiv K l v).symm (kernelSection K l v t)).val)=_
  rw [← inclusion_square]
  apply congrArg
  have he := originalEquiv_val K l v ((originalEquiv K l v).symm (kernelSection K l v t))
  rw [MulEquiv.apply_symm_apply] at he
  exact he.symm

theorem sourceEmbedding_injective : Function.Injective (sourceEmbedding K l v n hsize) := by
  intro t u he
  have hs : sourceSection K l v n hsize t=sourceSection K l v n hsize u := Subtype.ext he
  have hp := congrArg (sourceProjection K l v n hsize) hs
  simpa only [sourceProjection_sourceSection] using hp

def sourceLevi : Subgroup (Matrix.SpecialLinearGroup (Fin n) K) :=
  (sourceEmbedding K l v n hsize).range

theorem sourceLevi_le : sourceLevi K l v n hsize≤sourceParabolic K l v n hsize := by
  rintro x ⟨t,rfl⟩
  exact (sourceSection K l v n hsize t).property

theorem sourceLevi_eq_map : sourceLevi K l v n hsize=
    (specialLevi K l v).map (specialEquiv K l v n hsize).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨((originalEquiv K l v).symm (kernelSection K l v t)).val,?_,rfl⟩
    change Matrix.SpecialLinearGroup.toGL
      ((originalEquiv K l v).symm (kernelSection K l v t)).val ∈ levi K l v
    have he := originalEquiv_val K l v ((originalEquiv K l v).symm (kernelSection K l v t))
    rw [MulEquiv.apply_symm_apply] at he
    rw [← he]
    exact t.val.property
  · rintro ⟨y,hy,rfl⟩
    let t : MarkedLinearInflationPacketsR6.leviSpecial K l v :=
      ⟨⟨Matrix.SpecialLinearGroup.toGL y,hy⟩,
        GeneralLinearDeterminantQuotientR3.determinant_toGL K (Index l v) y⟩
    refine ⟨t,?_⟩
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [sourceEmbedding_toGL]
    exact inclusion_square K l v n hsize y

end Feit.MarkedLinearSourceLeviR6
