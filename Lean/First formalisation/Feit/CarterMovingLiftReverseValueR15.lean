import Feit.CarterMovingReverseReflectionR15
import Feit.CarterOriginalIndexR15
import Feit.CarterAdditiveGalleryR15

/-! The actual decreasing raw reverse on the next theta image of the original
induced vector, allowing different intermediate standard parabolics. The raw
source reverse is derived from the fixed-base facts; actual moving reflection,
landing and representation composition supply the required opposite order. -/
noncomputable section
namespace Feit.CarterMovingLiftReverseValueR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterMovingReverseReflectionR15 CarterTransportedRhoCompositionR15
open CarterAdditiveGalleryR15 RadicalAverageTranslationR14 CarterOriginalIndexR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem moving_reverse_value {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (L J K : Finset I) (hL : L ⊆ b.support) (hJ : J ⊆ b.support)
    (hK : K ⊆ b.support) (a : I) (ha : a ∈ b.support) (haJ : a ∉ J)
    (hwall : C.imageSimple (wall C longest b J a) J = K)
    (v : D.W) (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (f : standardInducedSpace C (standardGeometry C hgeo) L hL rho)
    (hcurrent : let rhoJ := (transportedRho C L J (m : G)
        (inverse_levi_mem C hBN hroot L J v hv m hm) rho);
      Representation.IsIrreducible rhoJ ∧ Cuspidal C J rhoJ ∧
        a ∉ Gamma C hgeo longest J rhoJ) :
    theta (K := ℂ) (C.radical b K) (C.representative (wall C longest b J a))
        (theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))⁻¹
          (theta (K := ℂ) (C.radical b K)
            ((C.lift (wall C longest b J a) * m : D.N) : G) f.val)) =
      ((((Fintype.card F : ℚ) ^ C.coxeter.length (wall C longest b J a) : ℚ) : ℂ))⁻¹ •
        theta (K := ℂ) (C.radical b K)
          ((C.lift (wall C longest b J a) * m : D.N) : G) f.val := by
  let rhoJ := transportedRho C L J (m : G)
    (inverse_levi_mem C hBN hroot L J v hv m hm) rho
  have hirr : Representation.IsIrreducible rhoJ := hcurrent.1
  have hcusp : Cuspidal C J rhoJ := hcurrent.2.1
  have hoff : a ∉ Gamma C hgeo longest J rhoJ := hcurrent.2.2
  let hn := inverse_levi_mem C hBN hroot J K (wall C longest b J a)
    hwall (C.lift (wall C longest b J a)) (C.lift_quotient (wall C longest b J a))
  have hraw (g : standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ) :
      theta (K := ℂ) (C.radical b J) (C.representative (wall C longest b J a))⁻¹
          (theta (K := ℂ) (C.radical b K) (C.representative (wall C longest b J a)) g.val) =
        (Nat.card (C.inversionU (wall C longest b J a)) : ℂ)⁻¹ • g.val := by
    have hg : g.val ∈ inducedSpace C hgeo J hJ rhoJ := by
      rw [← standardInducedSpace_eq C hgeo J hJ rhoJ]
      exact g.property
    exact raw_off_gamma_reverse C hgeo longest htwo hunramified hequal
      J K hJ hK a ha haJ d rhoJ hirr hcusp hoff hwall ⟨g.val, hg⟩
  have hreverse := moving_reflection C hBN hroot hproduct (standardGeometry C hgeo)
    J K hJ hK (wall C longest b J a) hwall (C.lift (wall C longest b J a))
    (C.lift_quotient (wall C longest b J a)) rhoJ
    (Nat.card (C.inversionU (wall C longest b J a)) : ℂ)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hraw
  have himage : C.imageSimple (wall C longest b J a * v) L = K := by
    rw [imageSimple_mul, hv, hwall]
  have hquot : QuotientGroup.mk' (D.B.subgroupOf D.N)
      (C.lift (wall C longest b J a) * m) = wall C longest b J a * v := by
    rw [map_mul, C.lift_quotient, hm]
  let hfinal := inverse_levi_mem C hBN hroot L K (wall C longest b J a * v)
    himage (C.lift (wall C longest b J a) * m) hquot
  have hrepresentation :
      transportedRho C J K (C.representative (wall C longest b J a)) hn rhoJ =
        transportedRho C L K ((C.lift (wall C longest b J a) * m : D.N) : G)
          hfinal rho :=
    transportedRho_comp C L J K (m : G) (C.representative (wall C longest b J a))
      (inverse_levi_mem C hBN hroot L J v hv m hm) hn hfinal rho
  have hmem := full_theta_mem_lift C hBN hroot (standardGeometry C hgeo)
    L K hL hK (wall C longest b J a * v) himage
    (C.lift (wall C longest b J a) * m) hquot rho f
  change theta (K := ℂ) (C.radical b K)
      ((C.lift (wall C longest b J a) * m : D.N) : G) f.val ∈
    standardInducedSpace C (standardGeometry C hgeo) K hK
      (transportedRho C L K ((C.lift (wall C longest b J a) * m : D.N) : G)
        hfinal rho) at hmem
  rw [← hrepresentation] at hmem
  have hvalue := hreverse ⟨theta (K := ℂ) (C.radical b K)
    ((C.lift (wall C longest b J a) * m : D.N) : G) f.val, hmem⟩
  simpa only [inversion_card C pin hproduct, Nat.cast_pow, Rat.cast_pow,
    Rat.cast_natCast, RootCoordinates.representative] using hvalue

end Feit.CarterMovingLiftReverseValueR15
