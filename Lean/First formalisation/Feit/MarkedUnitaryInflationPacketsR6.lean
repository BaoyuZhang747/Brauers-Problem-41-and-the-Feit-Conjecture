import Feit.OrdinaryInflationPacketsR6
import Feit.MarkedUnitarySpecialProjectionR6

/-! Actual marked GU parabolic-to-Levi inflation packets, with the proved
determinant-one restricted projection. The same original irreducible values
and their individual fields are retained in all characteristics and ranks. -/

noncomputable section
namespace Feit.MarkedUnitaryInflationPacketsR6
open MarkedUnitaryFlagR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryParabolicProjectionR6 MarkedUnitarySpecialProjectionR6
open OrdinarySurjectiveInflationR6 OrdinaryCyclicPacketSumR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

local instance finiteParabolic : Finite (parabolic F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteLevi : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def packetEquiv (psi : Irr (unitaryLevi F K hquad l v)) :
    Packet (leviSpecial F K hquad l v) psi ≃
      Packet (parabolicSpecial F K hquad l v)
        (inflate (leviProjection F K hquad l v) (leviProjection_surjective F K hquad l v) psi) :=
  OrdinaryInflationPacketsR6.packetEquiv (leviProjection F K hquad l v)
    (leviProjection_surjective F K hquad l v)
    (parabolicSpecial F K hquad l v) (leviSpecial F K hquad l v)
    (specialProjection F K hquad l v) (specialProjection_surjective F K hquad l v)
    (specialProjection_square F K hquad l v) psi

@[simp] theorem packetEquiv_apply (psi : Irr (unitaryLevi F K hquad l v))
    (beta : Packet (leviSpecial F K hquad l v) psi) (g : parabolicSpecial F K hquad l v) :
    (packetEquiv F K hquad l v psi beta).val g = beta.val (specialProjection F K hquad l v g) :=
  inflate_apply _ _ _ _

theorem packetEquiv_field (psi : Irr (unitaryLevi F K hquad l v))
    (beta : Packet (leviSpecial F K hquad l v) psi) :
    (packetEquiv F K hquad l v psi beta).val.field = beta.val.field :=
  OrdinaryInflationPacketsR6.packetEquiv_field _ _ _ _ _ _ _ _ _

theorem packetEquiv_symm_field (psi : Irr (unitaryLevi F K hquad l v))
    (beta : Packet (parabolicSpecial F K hquad l v)
      (inflate (leviProjection F K hquad l v) (leviProjection_surjective F K hquad l v) psi)) :
    ((packetEquiv F K hquad l v psi).symm beta).val.field = beta.val.field :=
  OrdinaryInflationPacketsR6.packetEquiv_symm_field _ _ _ _ _ _ _ _ _

end Feit.MarkedUnitaryInflationPacketsR6
