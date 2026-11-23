import Feit.CarterStableReverseReflectionR15

/-! Opposite-order raw reverse whenever the original wall preserves the
standard Levi index set. Actual lift geometry supplies normalization even
when the original inducing character is not stabilized. -/
noncomputable section
open scoped Classical
namespace Feit.CarterStableImageReverseR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterStableReverseReflectionR15
open RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem stable_image_off_gamma_opposite {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) (haJ : a ∉ J)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hoff : a ∉ Gamma C hgeo longest J rho)
    (hstable : C.imageSimple (wall C longest b J a) J = J) :
    ∃ hn : ∀ l : C.levi J,
        (MulAut.conj (C.representative (wall C longest b J a))⁻¹) (l : G) ∈ C.levi J,
      ∀ g : inducedSpace C hgeo J hJ
          (transportedRho C J J (C.representative (wall C longest b J a)) hn rho),
        theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))
          (theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))⁻¹ g.val) =
          (Nat.card (C.inversionU (wall C longest b J a)) : ℂ)⁻¹ • g.val := by
  have hn : ∀ l : C.levi J,
      (MulAut.conj (C.representative (wall C longest b J a))⁻¹) (l : G) ∈ C.levi J :=
    CarterArbitraryMovingThetaR15.inverse_levi_mem C hBN hroot J J
      (wall C longest b J a) hstable (C.lift (wall C longest b J a))
      (C.lift_quotient (wall C longest b J a))
  refine ⟨hn, ?_⟩
  apply stable_reflection C hgeo J hJ (C.representative (wall C longest b J a)) hn rho
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · exact raw_off_gamma_reverse C hgeo longest htwo hunramified hequal
      J J hJ hJ a ha haJ d rho hirr hcusp hoff hstable

end Feit.CarterStableImageReverseR15
