import Feit.MarkedUnitaryPacketReturnsR6
import Feit.StandardGeneralUnitaryAutomorphismsR3

/-! Literal standard GU coefficient actions commute with equality transport
of the rank. This also identifies the actual pullback character action. -/

noncomputable section
namespace Feit.MarkedUnitaryRankDomainR6
open MarkedUnitaryPacketReturnsR6 CenteredStandardUnitaryGroupR3
open StandardGeneralUnitaryAutomorphismsR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) {a b : ℕ} (hab : a=b) (tau : K ≃+* K)

theorem rankEquiv_coefficients (g : standardGU F K hquad a) :
    rankEquiv F K hquad hab (coefficientAutomorphism F K hquad a tau g)=
      coefficientAutomorphism F K hquad b tau (rankEquiv F K hquad hab g) := by
  subst b
  rfl

theorem pullback_coefficients (rho : Irr (standardGU F K hquad b)) :
    Irr.automorphism (coefficientAutomorphism F K hquad a tau)
      (VirtualFiberProduct.pullbackIrr (rankEquiv F K hquad hab) rho)=
    VirtualFiberProduct.pullbackIrr (rankEquiv F K hquad hab)
      (Irr.automorphism (coefficientAutomorphism F K hquad b tau) rho) := by
  subst b
  apply Irr.ext
  intro g
  simp only [Irr.automorphism_apply, VirtualFiberProduct.pullbackIrr_apply]
  rfl

end Feit.MarkedUnitaryRankDomainR6
