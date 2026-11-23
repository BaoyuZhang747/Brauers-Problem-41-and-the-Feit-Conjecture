import Feit.MarkedUnitarySourceLeviR6

/-! The paired determinant-one Levi is identified with its literal subgroup
of the original standard SU. Its genuine parabolic projection is split by
inclusion, and the same original inflated character has exactly these values. -/

noncomputable section
namespace Feit.MarkedUnitarySourceLeviEquivR6
open MarkedUnitarySourceLeviR6 MarkedUnitarySourceCoordinatesR6
open MarkedUnitaryDeterminantR6 CenteredStandardSpecialUnitaryR3
open OrdinarySurjectiveInflationR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v n : ℕ) (hsize : 2*l+v=n)

local instance finiteSU (r : ℕ) : Finite (standardSU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def leviEquiv : leviSpecial F K hquad l v ≃* sourceLevi F K hquad l v n hsize :=
  MulEquiv.ofBijective (sourceEmbedding F K hquad l v n hsize).rangeRestrict (by
    constructor
    · intro x y he
      exact sourceEmbedding_injective F K hquad l v n hsize
        (congrArg (fun z : sourceLevi F K hquad l v n hsize => z.val) he)
    · intro x
      obtain ⟨t,ht⟩ := x.property
      exact ⟨t,Subtype.ext ht⟩)

@[simp] theorem leviEquiv_val (t : leviSpecial F K hquad l v) :
    (leviEquiv F K hquad l v n hsize t).val=sourceEmbedding F K hquad l v n hsize t := rfl

def leviProjection : sourceParabolic F K hquad l v n hsize →* sourceLevi F K hquad l v n hsize :=
  (leviEquiv F K hquad l v n hsize).toMonoidHom.comp (sourceProjection F K hquad l v n hsize)

theorem leviProjection_surjective : Function.Surjective (leviProjection F K hquad l v n hsize) :=
  (leviEquiv F K hquad l v n hsize).surjective.comp (sourceProjection_surjective F K hquad l v n hsize)

def leviInclusion : sourceLevi F K hquad l v n hsize →* sourceParabolic F K hquad l v n hsize :=
  Subgroup.inclusion (sourceLevi_le F K hquad l v n hsize)

@[simp] theorem leviInclusion_val (t : sourceLevi F K hquad l v n hsize) :
    (leviInclusion F K hquad l v n hsize t).val=t.val := rfl

theorem leviProjection_inclusion (t : sourceLevi F K hquad l v n hsize) :
    leviProjection F K hquad l v n hsize (leviInclusion F K hquad l v n hsize t)=t := by
  obtain ⟨s,rfl⟩ := (leviEquiv F K hquad l v n hsize).surjective t
  change leviEquiv F K hquad l v n hsize
    (sourceProjection F K hquad l v n hsize (sourceSection F K hquad l v n hsize s))=_
  rw [sourceProjection_sourceSection]

def leviCharacter (theta : Irr (leviSpecial F K hquad l v)) : Irr (sourceLevi F K hquad l v n hsize) :=
  VirtualFiberProduct.pullbackIrr (leviEquiv F K hquad l v n hsize).symm theta

theorem leviCharacter_projection (theta : Irr (leviSpecial F K hquad l v))
    (u : sourceParabolic F K hquad l v n hsize) :
    leviCharacter F K hquad l v n hsize theta (leviProjection F K hquad l v n hsize u)=
      theta (sourceProjection F K hquad l v n hsize u) := by
  rw [leviCharacter,VirtualFiberProduct.pullbackIrr_apply]
  exact congrArg theta ((leviEquiv F K hquad l v n hsize).symm_apply_apply _)

theorem leviCharacter_field (theta : Irr (leviSpecial F K hquad l v)) :
    (leviCharacter F K hquad l v n hsize theta).field=theta.field :=
  VirtualCentralizer.pullbackIrr_field _ _

theorem sourceCharacter_inflation (theta : Irr (leviSpecial F K hquad l v)) :
    sourceCharacter F K hquad l v n hsize
      (MarkedUnitaryOriginalPacketR6.originalInflated F K hquad l v theta)=
        inflate (leviProjection F K hquad l v n hsize)
          (leviProjection_surjective F K hquad l v n hsize)
          (leviCharacter F K hquad l v n hsize theta) := by
  apply Irr.ext
  intro u
  obtain ⟨s,rfl⟩ := (MarkedUnitarySourceCoordinatesR6.parabolicEquiv F K hquad l v n hsize).surjective u
  rw [sourceCharacter_original,inflate_apply,leviCharacter_projection,
    MarkedUnitaryOriginalPacketR6.originalInflated_apply]
  change theta (MarkedUnitaryStandardInflationPacketsR6.lowerProjection F K hquad l v
    (MarkedUnitaryOriginalPacketR6.originalEquiv F K hquad l v s))=
      theta (MarkedUnitaryStandardInflationPacketsR6.lowerProjection F K hquad l v
        (MarkedUnitaryOriginalPacketR6.originalEquiv F K hquad l v
          ((MarkedUnitarySourceCoordinatesR6.parabolicEquiv F K hquad l v n hsize).symm
            (MarkedUnitarySourceCoordinatesR6.parabolicEquiv F K hquad l v n hsize s))))
  rw [MulEquiv.symm_apply_apply]

theorem sourceCharacter_inflation_values (theta : Irr (leviSpecial F K hquad l v))
    (u : sourceParabolic F K hquad l v n hsize) :
    sourceCharacter F K hquad l v n hsize
      (MarkedUnitaryOriginalPacketR6.originalInflated F K hquad l v theta) u=
        leviCharacter F K hquad l v n hsize theta (leviProjection F K hquad l v n hsize u) := by
  rw [sourceCharacter_inflation,inflate_apply]

end Feit.MarkedUnitarySourceLeviEquivR6
