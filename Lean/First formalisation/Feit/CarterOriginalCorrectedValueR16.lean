import Feit.CarterOriginalCorrectedPeriodR16

/-! The literal function value of the original corrected operator. The same
original coinduced carrier and chosen Xi supply every moving-carrier witness.
No fixed representative, period, inverse or support-line equation is assumed. -/
noncomputable section
namespace Feit.CarterOriginalCorrectedValueR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterOriginalCorrectedPeriodR16
open CarterArbitraryMovingThetaR15 CarterTransportedBaseR15
open CyclicLiftGeometryR14 (lift)
open CyclicLiftSourceTransportR14 (action sourceUnit lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Ξ : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (lowerHom F.phi (C.levi J) (C.representative u) l) = ρ l)

theorem corrected_value (z : ℚ)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ ρ) :
    (corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z f).val =
      CarterThetaCoefficientReturnR14.rationalTheta (K := ℂ)
        (C.radical b J) (C.representative u) (z ^ C.coxeter.length u)
        (RadicalSemilinearReturnR13.transport F.phi
          (sourceUnit F.phi (C.levi J) (C.representative u) Ξ).val f.val) := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (movedBase C u b) J (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (movedBase C u b) J).subgroupOf
    (C.parabolic (movedBase C u b) J)).Normal := h'.normal
  exact CyclicLiftCorrectedCarrierR14.corrected_value
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (movedBase C u b) J) (C.radical (movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product ρ F.phi (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu)
    Ξ hext (original_parabolic_map C hBN hroot F J u hu)
    (by
      intro x hx
      rw [← original_radical_map C hBN hroot F J u hu]
      exact ⟨x, hx, rfl⟩)
    (z ^ C.coxeter.length u) f

end Feit.CarterOriginalCorrectedValueR16
