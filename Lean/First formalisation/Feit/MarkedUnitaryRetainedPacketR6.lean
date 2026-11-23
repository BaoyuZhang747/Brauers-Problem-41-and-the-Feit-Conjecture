import Feit.MarkedUnitaryRetainedLowerR6
import Feit.MarkedUnitaryStandardInflationPacketsR6
import Feit.OrdinaryRestrictedPacketCovarianceR6

/-! The retained original SU automorphism acts on the actual standard
parabolic inflation packet via its induced paired-Levi automorphism.
The character covariance remains explicit at this structural boundary. -/

noncomputable section
namespace Feit.MarkedUnitaryRetainedPacketR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryDeterminantR6 MarkedUnitaryStandardInflationPacketsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3
open OrdinaryCyclicPacketSumR6 OrdinaryRestrictedPacketCovarianceR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance : Finite (standardParabolic F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v))
  (E : MulAut (standardGU F K hquad (2*l+v)))
  (hE : ∀ x, E (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x))
  (EP : MulAut (standardParabolic F K hquad l v)) (hEP : ∀ t, (EP t).val=E t.val)

def lowerAction : MulAut (standardLower F K hquad l v) :=
  lowerParabolic _ EP
    (MarkedUnitaryRetainedLowerR6.lower_parabolic_mem_iff F K hquad l v b E hE EP hEP)

theorem lowerAction_val (g : standardLower F K hquad l v) :
    (lowerAction F K hquad l v b E hE EP hEP g).val.val=E g.val.val := hEP g.val

theorem lowerAction_toGU (g : standardLower F K hquad l v)
    (x : standardSU F K hquad (2*l+v)) (hx : g.val.val=toGU F K hquad (2*l+v) x) :
    (lowerAction F K hquad l v b E hE EP hEP g).val.val=
      toGU F K hquad (2*l+v) (b.val x) := by
  rw [lowerAction_val,hx,hE]

variable (EL : MulAut (unitaryLevi F K hquad l v))
  (hsquare : ∀ t, standardProjection F K hquad l v (EP t)=EL (standardProjection F K hquad l v t))

include hsquare in
theorem exists_same_packet (psi : Irr (unitaryLevi F K hquad l v))
    (ell : normOneUnits F K hquad →* ℂˣ)
    (hcov : Irr.automorphism EL psi=psi.twist (ell.comp (leviDet F K hquad l v)))
    (theta : Packet (leviSpecial F K hquad l v) psi) :
    ∃ beta : Packet (leviSpecial F K hquad l v) psi,
      Irr.automorphism (lowerAction F K hquad l v b E hE EP hEP)
        (packetEquiv F K hquad l v psi theta).val=(packetEquiv F K hquad l v psi beta).val := by
  apply OrdinaryRestrictedPacketCovarianceR6.exists_same_packet
    (standardLower F K hquad l v) (leviSpecial F K hquad l v) EP EL
    (MarkedUnitaryRetainedLowerR6.lower_parabolic_mem_iff F K hquad l v b E hE EP hEP)
    (MarkedUnitaryRetainedLowerR6.lower_levi_mem_iff F K hquad l v b E hE EP hEP EL hsquare)
    (standardProjection F K hquad l v) (lowerProjection F K hquad l v)
    (lowerProjection_square F K hquad l v) hsquare
    (standardProjection_surjective F K hquad l v) (lowerProjection_surjective F K hquad l v)
    psi _ _ hcov theta
  intro g
  change ell (leviDet F K hquad l v g.val)=1
  rw [show leviDet F K hquad l v g.val=1 from g.property,map_one]

end Feit.MarkedUnitaryRetainedPacketR6
