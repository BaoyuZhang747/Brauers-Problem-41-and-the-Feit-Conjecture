import Feit.OrdinaryInflationPacketsR6
import Feit.MarkedLinearParabolicProjectionR6

/-! Inflation packets for the literal marked GL parabolic and its diagonal
Levi. Both lower groups are their actual determinant kernels. Projection,
surjectivity, packet correspondence and individual fields are derived. -/

noncomputable section
namespace Feit.MarkedLinearInflationPacketsR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open OrdinarySurjectiveInflationR6 OrdinaryCyclicPacketSumR6

variable (K : Type) [Field K] (l v : ℕ)

abbrev parabolicSpecial : Subgroup (parabolic K l v) :=
  (Matrix.GeneralLinearGroup.det.ker).subgroupOf (parabolic K l v)

abbrev leviSpecial : Subgroup (levi K l v) :=
  (Matrix.GeneralLinearGroup.det.ker).subgroupOf (levi K l v)

def specialProjection : parabolicSpecial K l v →* leviSpecial K l v :=
  ((leviProjection K l v).comp (parabolicSpecial K l v).subtype).codRestrict _
    (fun g => by
      change Matrix.GeneralLinearGroup.det (leviProjection K l v g.val).val = 1
      rw [leviProjection_det]
      exact g.property)

@[simp] theorem specialProjection_square (g : parabolicSpecial K l v) :
    (specialProjection K l v g).val = leviProjection K l v g.val := rfl

theorem specialProjection_surjective : Function.Surjective (specialProjection K l v) := by
  intro g
  refine ⟨⟨leviInclusion K l v g.val, ?_⟩, ?_⟩
  · exact g.property
  · apply Subtype.ext
    exact leviProjection_inclusion K l v g.val

variable [Finite K]

def packetEquiv (psi : Irr (levi K l v)) :
    Packet (leviSpecial K l v) psi ≃
      Packet (parabolicSpecial K l v)
        (inflate (leviProjection K l v) (leviProjection_surjective K l v) psi) :=
  OrdinaryInflationPacketsR6.packetEquiv (leviProjection K l v)
    (leviProjection_surjective K l v) (parabolicSpecial K l v) (leviSpecial K l v)
    (specialProjection K l v) (specialProjection_surjective K l v)
    (specialProjection_square K l v) psi

@[simp] theorem packetEquiv_apply (psi : Irr (levi K l v))
    (beta : Packet (leviSpecial K l v) psi) (g : parabolicSpecial K l v) :
    (packetEquiv K l v psi beta).val g = beta.val (specialProjection K l v g) :=
  inflate_apply _ _ _ _

theorem packetEquiv_field (psi : Irr (levi K l v)) (beta : Packet (leviSpecial K l v) psi) :
    (packetEquiv K l v psi beta).val.field = beta.val.field :=
  OrdinaryInflationPacketsR6.packetEquiv_field _ _ _ _ _ _ _ _ _

theorem packetEquiv_symm_field (psi : Irr (levi K l v))
    (beta : Packet (parabolicSpecial K l v)
      (inflate (leviProjection K l v) (leviProjection_surjective K l v) psi)) :
    ((packetEquiv K l v psi).symm beta).val.field = beta.val.field :=
  OrdinaryInflationPacketsR6.packetEquiv_symm_field _ _ _ _ _ _ _ _ _

end Feit.MarkedLinearInflationPacketsR6
