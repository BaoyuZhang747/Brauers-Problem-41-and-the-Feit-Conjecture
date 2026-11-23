import Feit.CarterOriginalMovingThetaR15

/-! Discharge the original carrier's raw-reduction and moving-landing predicates
from the actual averages. Arbitrary inverse-membership witnesses give the same
transported representation. No predicate below is assumed as an input. -/
noncomputable section
namespace Feit.CarterOriginalCarrierBridgesR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterMovingLeviEquivR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem fullToReducedIdentity (hG1 : FullToReducedGeometry C)
    (hgeo : LeviGeometry C) : FullToReducedIdentity C hgeo := by
  intro J K hJ hK w hw d rho f
  let hs : StandardLeviSplits C := ⟨hgeo.full b, hgeo.local_split b, hgeo.local_le b⟩
  exact CarterOriginalAveragesR15.full_to_reduced C hG1 hs J K hJ hK w hw rho f

theorem transportedRho_eq_movedRho {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (J K : Finset I)
    (w : D.W) (hw : C.imageSimple w J = K)
    (h : ∀ l : C.levi K, (MulAut.conj (C.representative w)⁻¹) (l : G) ∈ C.levi J)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    transportedRho C J K (C.representative w) h rho =
      movedRho C hBN hroot w J K hw rho := by
  apply MonoidHom.ext
  intro l
  change rho (conjugateLeviMap C J K (C.representative w) h l) =
    rho ((leviEquiv C hBN hroot w J K hw).symm l)
  apply congrArg rho
  apply Subtype.ext
  change (C.representative w)⁻¹ * (l : G) * ((C.representative w)⁻¹)⁻¹ =
    (C.representative w)⁻¹ * (l : G) * C.representative w
  rw [inv_inv]

theorem movingLanding {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C) :
    MovingLanding C hgeo := by
  intro J K hJ hK w hw h d rho f
  let hs : StandardLeviSplits C := ⟨hgeo.full b, hgeo.local_split b, hgeo.local_le b⟩
  have hrho := transportedRho_eq_movedRho C hBN hroot J K w hw h rho
  change RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b K)
      (C.representative w) f.val ∈
    standardInducedSpace C hs K hK (transportedRho C J K (C.representative w) h rho)
  rw [hrho]
  exact CarterOriginalMovingThetaR15.full_theta_mem C hBN hroot hs J K hJ hK w hw rho f

end Feit.CarterOriginalCarrierBridgesR15
