import Feit.CarterMovingRankOneR15

/-! Field transport and moving the original inducing representation commute
literally, because the original field action fixes each chosen Weyl lift. -/
noncomputable section
namespace Feit.CarterMovingFieldRepresentationR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingLeviEquivR15 CarterMovingRankOneR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)

theorem phiLevi_moving (w : D.W) (J J' : Finset I) (hJ : C.imageSimple w J = J')
    (l : C.levi J) :
    F.phiLevi J' (leviEquiv C hBN hroot w J J' hJ l) =
      leviEquiv C hBN hroot w J J' hJ (F.phiLevi J l) := by
  apply Subtype.ext
  change F.phi (C.representative w * (l : G) * (C.representative w)⁻¹) =
    C.representative w * F.phi (l : G) * (C.representative w)⁻¹
  rw [map_mul, map_mul, map_inv, F.fixes_representatives]

theorem phiLevi_moving_symm (w : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (l : C.levi J') :
    (F.phiLevi J).symm ((leviEquiv C hBN hroot w J J' hJ).symm l) =
      (leviEquiv C hBN hroot w J J' hJ).symm ((F.phiLevi J').symm l) := by
  apply (F.phiLevi J).injective
  rw [MulEquiv.apply_symm_apply]
  apply (leviEquiv C hBN hroot w J J' hJ).injective
  rw [MulEquiv.apply_symm_apply, ← phiLevi_moving C hBN hroot F,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem fieldRho_movedRho (w : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    F.fieldRho J' (movedRho C hBN hroot w J J' hJ ρ) =
      movedRho C hBN hroot w J J' hJ (F.fieldRho J ρ) := by
  apply MonoidHom.ext
  intro l
  change ρ ((leviEquiv C hBN hroot w J J' hJ).symm ((F.phiLevi J').symm l)) =
    ρ ((F.phiLevi J).symm ((leviEquiv C hBN hroot w J J' hJ).symm l))
  rw [phiLevi_moving_symm C hBN hroot F]

end Feit.CarterMovingFieldRepresentationR15
