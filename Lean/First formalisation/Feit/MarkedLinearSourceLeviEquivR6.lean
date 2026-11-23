import Feit.MarkedLinearSourceLeviR6

/-! The determinant-one block Levi is identified with its literal subgroup
of the original SL(Fin n). Its parabolic projection is split by inclusion. -/

noncomputable section
namespace Feit.MarkedLinearSourceLeviEquivR6
open MarkedLinearSourceLeviR6 MarkedLinearSourceCoordinatesR6

variable (K : Type) [Field K] [Finite K] (l v n : ℕ) (hsize : 2*l+v=n)

def leviEquiv : MarkedLinearInflationPacketsR6.leviSpecial K l v ≃*
    sourceLevi K l v n hsize :=
  MulEquiv.ofBijective (sourceEmbedding K l v n hsize).rangeRestrict (by
    constructor
    · intro x y he
      exact sourceEmbedding_injective K l v n hsize
        (congrArg (fun z : sourceLevi K l v n hsize => z.val) he)
    · intro x
      obtain ⟨t,ht⟩ := x.property
      exact ⟨t,Subtype.ext ht⟩)

@[simp] theorem leviEquiv_val (t : MarkedLinearInflationPacketsR6.leviSpecial K l v) :
    (leviEquiv K l v n hsize t).val=sourceEmbedding K l v n hsize t := rfl

def leviProjection : sourceParabolic K l v n hsize →* sourceLevi K l v n hsize :=
  (leviEquiv K l v n hsize).toMonoidHom.comp (sourceProjection K l v n hsize)

theorem leviProjection_surjective : Function.Surjective (leviProjection K l v n hsize) :=
  (leviEquiv K l v n hsize).surjective.comp (sourceProjection_surjective K l v n hsize)

def leviInclusion : sourceLevi K l v n hsize →* sourceParabolic K l v n hsize :=
  Subgroup.inclusion (sourceLevi_le K l v n hsize)

@[simp] theorem leviInclusion_val (t : sourceLevi K l v n hsize) :
    (leviInclusion K l v n hsize t).val=t.val := rfl

theorem leviProjection_inclusion (t : sourceLevi K l v n hsize) :
    leviProjection K l v n hsize (leviInclusion K l v n hsize t)=t := by
  obtain ⟨s,rfl⟩ := (leviEquiv K l v n hsize).surjective t
  change leviEquiv K l v n hsize
    (sourceProjection K l v n hsize (sourceSection K l v n hsize s))=_
  rw [sourceProjection_sourceSection]

def leviCharacter (theta : Irr (MarkedLinearInflationPacketsR6.leviSpecial K l v)) :
    Irr (sourceLevi K l v n hsize) :=
  VirtualFiberProduct.pullbackIrr (leviEquiv K l v n hsize).symm theta

theorem leviCharacter_projection
    (theta : Irr (MarkedLinearInflationPacketsR6.leviSpecial K l v))
    (u : sourceParabolic K l v n hsize) :
    leviCharacter K l v n hsize theta (leviProjection K l v n hsize u)=
      theta (sourceProjection K l v n hsize u) := by
  rw [leviCharacter,VirtualFiberProduct.pullbackIrr_apply]
  exact congrArg theta ((leviEquiv K l v n hsize).symm_apply_apply _)

end Feit.MarkedLinearSourceLeviEquivR6
