import Feit.MarkedUnitaryStandardLowerProjectionR6
import Feit.OrdinaryInflationPacketsR6

/-! Inflation packets in the actual standard GU parabolic. Its lower group
is the original SU image intersection, and the restricted projection onto
the genuine determinant-one paired Levi is derived from the proved image. -/

noncomputable section
namespace Feit.MarkedUnitaryStandardInflationPacketsR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open OrdinarySurjectiveInflationR6 OrdinaryCyclicPacketSumR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance : Finite (standardParabolic F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

abbrev standardLower : Subgroup (standardParabolic F K hquad l v) :=
  (toGU F K hquad (2*l+v)).range.subgroupOf (standardParabolic F K hquad l v)

instance standardLower_normal : (standardLower F K hquad l v).Normal := by
  change ((StandardUnitaryDeterminantQuotientR3.specialImage F K hquad (2*l+v)).subgroupOf
    (standardParabolic F K hquad l v)).Normal
  infer_instance

def lowerProjection : standardLower F K hquad l v →* leviSpecial F K hquad l v :=
  ((standardProjection F K hquad l v).comp (standardLower F K hquad l v).subtype).codRestrict _
    (fun g => by
      rw [← MarkedUnitaryStandardLowerProjectionR6.standardLower_image F K hquad l v]
      exact ⟨g.val,g.property,rfl⟩)

@[simp] theorem lowerProjection_square (g : standardLower F K hquad l v) :
    (lowerProjection F K hquad l v g).val=standardProjection F K hquad l v g.val := rfl

theorem lowerProjection_surjective : Function.Surjective (lowerProjection F K hquad l v) := by
  intro g
  have hg := (le_of_eq (MarkedUnitaryStandardLowerProjectionR6.standardLower_image
    F K hquad l v).symm) g.property
  obtain ⟨t,ht,he⟩ := hg
  exact ⟨⟨t,ht⟩,Subtype.ext he⟩

def packetEquiv (psi : Irr (unitaryLevi F K hquad l v)) :
    Packet (leviSpecial F K hquad l v) psi ≃
      Packet (standardLower F K hquad l v)
        (inflate (standardProjection F K hquad l v)
          (standardProjection_surjective F K hquad l v) psi) :=
  OrdinaryInflationPacketsR6.packetEquiv (standardProjection F K hquad l v)
    (standardProjection_surjective F K hquad l v)
    (standardLower F K hquad l v) (leviSpecial F K hquad l v)
    (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
    (lowerProjection_square F K hquad l v) psi

@[simp] theorem packetEquiv_apply (psi : Irr (unitaryLevi F K hquad l v))
    (beta : Packet (leviSpecial F K hquad l v) psi) (g : standardLower F K hquad l v) :
    (packetEquiv F K hquad l v psi beta).val g=beta.val (lowerProjection F K hquad l v g) :=
  inflate_apply _ _ _ _

theorem packetEquiv_field (psi : Irr (unitaryLevi F K hquad l v))
    (beta : Packet (leviSpecial F K hquad l v) psi) :
    (packetEquiv F K hquad l v psi beta).val.field=beta.val.field :=
  OrdinaryInflationPacketsR6.packetEquiv_field _ _ _ _ _ _ _ _ _

end Feit.MarkedUnitaryStandardInflationPacketsR6
