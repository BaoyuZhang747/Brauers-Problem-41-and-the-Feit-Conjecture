import Feit.CarterSourceFieldCharacterR15
import Feit.CarterMovingPairStabilizerR15
import Feit.CarterFieldGammaR14
import Feit.CarterGammaCharacterR15

/-! The SAME actual extension Xi identifies the field-moved character.
Consequently conjugating a stabilizing Weyl element by its original u again
stabilizes the original pair. No target-pair stability is an input. -/
noncomputable section
namespace Feit.CarterSourceConjugatePairR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterMovingPairStabilizerR15
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (u : D.W)
  (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)

include hBN hroot hu hext in
theorem pairStabilizes_conjugate (v : D.W) (hv : pairStabilizes C J rho v) :
    pairStabilizes C J rho (u * v * u⁻¹) := by
  have hm := (pairStabilizes_moving_iff C hBN hroot u v J J hu rho).mpr hv
  have hf := (F.pairStabilizes_field_iff J
    (movedRho C hBN hroot u J J hu rho) (u * v * u⁻¹)).mpr hm
  exact (CarterGammaCharacterR15.pairStabilizes_iff C J
    (F.fieldRho J (movedRho C hBN hroot u J J hu rho)) rho
    (CarterSourceFieldCharacterR15.field_moved_character C hBN hroot F J u hu rho Xi hext)
    (u * v * u⁻¹)).mp hf

end Feit.CarterSourceConjugatePairR16
