import Feit.CarterOriginalCorrectedPeriodR16

/-! The literal induced representation and covariance of the original corrected
operator. The source extension supplies its actual moving carrier. No inverse,
period, normalized composition or Hecke action is assumed here. -/
noncomputable section
namespace Feit.CarterOriginalCorrectedActionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterOriginalCorrectedPeriodR16
open CarterArbitraryMovingThetaR15 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (J : Finset I) (hJ : J ⊆ b.support)
  {d : ℕ} (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

def induced : Representation ℂ G
    (standardInducedSpace C (standardGeometry C hgeo) J hJ ρ) := by
  let h := hgeo.full b J hJ
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  exact Representation.coind (C.parabolic b J).subtype
    (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right h.disjoint h.product ρ)

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u J = J)
  (Ξ : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)

theorem corrected_right (z : ℚ) (g : G)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ ρ) :
    corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z
        (induced C hgeo J hJ ρ g f) =
      induced C hgeo J hJ ρ (F.phi g)
        (corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z f) := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (CarterTransportedBaseR15.movedBase C u b) J
    (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (CarterTransportedBaseR15.movedBase C u b) J).subgroupOf
    (C.parabolic (CarterTransportedBaseR15.movedBase C u b) J)).Normal := h'.normal
  exact CyclicLiftCorrectedCarrierR14.corrected_right
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (CarterTransportedBaseR15.movedBase C u b) J)
    (C.radical (CarterTransportedBaseR15.movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product ρ F.phi (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu)
    Ξ hext (original_parabolic_map C hBN hroot F J u hu)
    (by
      intro x hx
      rw [← original_radical_map C hBN hroot F J u hu]
      exact ⟨x, hx, rfl⟩)
    (z ^ C.coxeter.length u) g f

theorem corrected_mul (z : ℚ) (g : G) :
    corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z * induced C hgeo J hJ ρ g =
      induced C hgeo J hJ ρ (F.phi g) * corrected C hBN hroot hgeo F J hJ u hu ρ Ξ hext z := by
  apply LinearMap.ext
  exact corrected_right C hgeo J hJ ρ hBN hroot F u hu Ξ hext z g

end Feit.CarterOriginalCorrectedActionR16
