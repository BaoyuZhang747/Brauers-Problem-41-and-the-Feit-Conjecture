import Feit.CarterStableImageReverseR15
import Feit.CarterOriginalIndexR15
import Feit.CarterAdditiveGalleryR15

/-! The stable-wall raw reverse on the literal next theta image of the original
induced vector. Actual landing and transportedRho composition identify its
carrier; the root product counts its scalar. The current source conditions
remain explicit internal obligations, without a supplied reverse equation. -/
noncomputable section
namespace Feit.CarterStableLiftReverseValueR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterStableImageReverseR15 CarterArbitraryMovingThetaR15
open CarterOffGammaRawReverseR15
open CarterTransportedRhoCompositionR15 CarterAdditiveGalleryR15
open RadicalAverageTranslationR14 CarterOriginalIndexR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem stable_reverse_value {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C)
    (L J : Finset I) (hL : L ⊆ b.support) (hJ : J ⊆ b.support)
    (a : I) (ha : a ∈ b.support) (haJ : a ∉ J)
    (v : D.W) (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (f : standardInducedSpace C (standardGeometry C hgeo) L hL rho)
    (hcurrent : let rhoJ := (transportedRho C L J (m : G)
        (inverse_levi_mem C hBN hroot L J v hv m hm) rho);
      Representation.IsIrreducible rhoJ ∧ Cuspidal C J rhoJ ∧
        a ∉ Gamma C hgeo longest J rhoJ)
    (hstable : C.imageSimple (wall C longest b J a) J = J) :
    theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))
        (theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))⁻¹
          (theta (K := ℂ) (C.radical b J)
            ((C.lift (wall C longest b J a) * m : D.N) : G) f.val)) =
      ((((Fintype.card F : ℚ) ^ C.coxeter.length (wall C longest b J a) : ℚ) : ℂ))⁻¹ •
        theta (K := ℂ) (C.radical b J)
          ((C.lift (wall C longest b J a) * m : D.N) : G) f.val := by
  let rhoJ := transportedRho C L J (m : G)
    (inverse_levi_mem C hBN hroot L J v hv m hm) rho
  have hirr : Representation.IsIrreducible rhoJ := hcurrent.1
  have hcusp : Cuspidal C J rhoJ := hcurrent.2.1
  have hoff : a ∉ Gamma C hgeo longest J rhoJ := hcurrent.2.2
  obtain ⟨hn, hreverse⟩ := stable_image_off_gamma_opposite C hBN hroot hgeo
    longest htwo hunramified hequal J hJ a ha haJ rhoJ hirr hcusp hoff hstable
  have himage : C.imageSimple (wall C longest b J a * v) L = J := by
    rw [imageSimple_mul, hv, hstable]
  have hquot : QuotientGroup.mk' (D.B.subgroupOf D.N)
      (C.lift (wall C longest b J a) * m) = wall C longest b J a * v := by
    rw [map_mul, C.lift_quotient, hm]
  let hfinal := inverse_levi_mem C hBN hroot L J (wall C longest b J a * v)
    himage (C.lift (wall C longest b J a) * m) hquot
  have hrepresentation :
      transportedRho C J J (C.representative (wall C longest b J a)) hn rhoJ =
        transportedRho C L J ((C.lift (wall C longest b J a) * m : D.N) : G)
          hfinal rho :=
    transportedRho_comp C L J J (m : G) (C.representative (wall C longest b J a))
      (inverse_levi_mem C hBN hroot L J v hv m hm) hn hfinal rho
  have hmem := full_theta_mem_lift C hBN hroot (standardGeometry C hgeo)
    L J hL hJ (wall C longest b J a * v) himage
    (C.lift (wall C longest b J a) * m) hquot rho f
  change theta (K := ℂ) (C.radical b J)
      ((C.lift (wall C longest b J a) * m : D.N) : G) f.val ∈
    standardInducedSpace C (standardGeometry C hgeo) J hJ
      (transportedRho C L J ((C.lift (wall C longest b J a) * m : D.N) : G)
        hfinal rho) at hmem
  rw [← hrepresentation, standardInducedSpace_eq C hgeo J hJ
    (transportedRho C J J (C.representative (wall C longest b J a)) hn rhoJ)] at hmem
  have hvalue := hreverse ⟨theta (K := ℂ) (C.radical b J)
    ((C.lift (wall C longest b J a) * m : D.N) : G) f.val, hmem⟩
  simpa only [inversion_card C pin hproduct, Nat.cast_pow, Rat.cast_pow,
    Rat.cast_natCast] using hvalue

end Feit.CarterStableLiftReverseValueR15
