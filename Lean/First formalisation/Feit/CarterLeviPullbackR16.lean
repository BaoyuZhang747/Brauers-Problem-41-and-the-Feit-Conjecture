import Feit.CarterTransportedCuspidalR15
import Feit.CarterMovingRankOneR15

/-! Pull the SAME target Levi representation through the actual forward
Levi equivalence. Its inverse lift supplies the already proved cuspidality
transport, and moving it forward returns the original representation exactly. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLeviPullbackR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingLeviEquivR15 CarterMovingRankOneR15
open CarterArbitraryMovingThetaR15 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {d : ℕ}

def pullRho (w : D.W) (J K : Finset I) (hw : C.imageSimple w J = K)
    (rho : Representation ℂ (C.levi K) (Fin d → ℂ)) :
    Representation ℂ (C.levi J) (Fin d → ℂ) :=
  rho.comp (leviEquiv C hBN hroot w J K hw).toMonoidHom

theorem movedRho_pullRho (w : D.W) (J K : Finset I)
    (hw : C.imageSimple w J = K)
    (rho : Representation ℂ (C.levi K) (Fin d → ℂ)) :
    movedRho C hBN hroot w J K hw (pullRho C hBN hroot w J K hw rho) = rho := by
  apply MonoidHom.ext
  intro l
  change rho ((leviEquiv C hBN hroot w J K hw)
    ((leviEquiv C hBN hroot w J K hw).symm l)) = rho l
  rw [MulEquiv.apply_symm_apply]

theorem pullRho_isIrreducible_iff (w : D.W) (J K : Finset I)
    (hw : C.imageSimple w J = K)
    (rho : Representation ℂ (C.levi K) (Fin d → ℂ)) :
    Representation.IsIrreducible (pullRho C hBN hroot w J K hw rho) ↔
      Representation.IsIrreducible rho :=
  Feit.isIrreducible_comp_iff_of_surjective rho
    (leviEquiv C hBN hroot w J K hw).toMonoidHom
    (leviEquiv C hBN hroot w J K hw).surjective

theorem pullRho_cuspidal (hproduct : ReducedWordProduct C)
    (hcomm : OrderedCommutators C) (hgeo : StandardLeviSplits C)
    (w : D.W) (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (hw : C.imageSimple w J = K)
    (rho : Representation ℂ (C.levi K) (Fin d → ℂ)) (hcusp : Cuspidal C K rho) :
    Cuspidal C J (pullRho C hBN hroot w J K hw rho) := by
  have hback : C.imageSimple w⁻¹ K = J := by
    rw [← hw, imageSimple_inv]
  have hquot : QuotientGroup.mk' (D.B.subgroupOf D.N) (C.lift w)⁻¹ = w⁻¹ := by
    rw [map_inv, C.lift_quotient]
  have he : (leviEquiv C hBN hroot w J K hw).toMonoidHom =
      conjugateLeviMap C K J ((C.lift w)⁻¹ : D.N)
        (inverse_levi_mem C hBN hroot K J w⁻¹ hback (C.lift w)⁻¹ hquot) := by
    apply MonoidHom.ext
    intro l
    apply Subtype.ext
    change C.representative w * (l : G) * (C.representative w)⁻¹ =
      (((C.lift w)⁻¹ : D.N) : G)⁻¹ * (l : G) *
        ((((C.lift w)⁻¹ : D.N) : G)⁻¹)⁻¹
    simp only [Subgroup.coe_inv, inv_inv, RootCoordinates.representative]
  have ht := CarterTransportedCuspidalR15.transportedRho_cuspidal
    C hBN hroot hproduct hcomm hgeo K J hK hJ w⁻¹ hback
    (C.lift w)⁻¹ hquot rho hcusp
  change Cuspidal C J (rho.comp (conjugateLeviMap C K J
    (((C.lift w)⁻¹ : D.N) : G)
    (inverse_levi_mem C hBN hroot K J w⁻¹ hback (C.lift w)⁻¹ hquot))) at ht
  rw [← he] at ht
  exact ht

end Feit.CarterLeviPullbackR16
