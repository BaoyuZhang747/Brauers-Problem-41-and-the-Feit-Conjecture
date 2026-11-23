import Feit.CarterOriginalAmbientCoinductionR25
import Feit.CoinducedSupportedExtensionR16

/-! Actual induction from the prescribed parabolic cyclic extension identifies
with the original field-operator representation through the established
finite-index induction/coinduction equivalence and literal restriction at inl. -/
noncomputable section
namespace Feit.CarterOriginalAmbientInductionR25
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftQuotientR14 (carrier)
open CarterOriginalAmbientCoinductionR25 (sourceInflation coinductionEquiv)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

def inductionEquiv :
    Representation.Equiv
      (Representation.ind (carrier F.phi (C.parabolic b J) 1).subtype
        (sourceInflation C hgeo F J hJ Xi))
      (CarterOriginalFieldOperatorR25.extension C hgeo F J hJ rho Xi hext) := by
  letI : (carrier F.phi (C.parabolic b J) 1).FiniteIndex := inferInstance
  exact (FiniteIndexInductionEquiv.equiv (carrier F.phi (C.parabolic b J) 1)
    (sourceInflation C hgeo F J hJ Xi)).trans
      (coinductionEquiv C hgeo F J hJ rho Xi hext)

theorem inductionEquiv_apply
    (f : Representation.IndV (carrier F.phi (C.parabolic b J) 1).subtype
      (sourceInflation C hgeo F J hJ Xi)) (x : G) :
    (inductionEquiv C hgeo F J hJ rho Xi hext f).val x =
      (FiniteIndexInductionEquiv.equiv (carrier F.phi (C.parabolic b J) 1)
        (sourceInflation C hgeo F J hJ Xi) f).val (SemidirectProduct.inl x) := rfl

end Feit.CarterOriginalAmbientInductionR25
