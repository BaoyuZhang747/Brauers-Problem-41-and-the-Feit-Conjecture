import Feit.CarterOppositionGammaFactorR24
import Feit.CarterProjectiveCompositionR24

/-! The off-Gamma factor of the original opposition has an exact averaged
inverse product. The actual gallery defect supplies the exponent before all
inputs. No source-character fixedness or scalar full-opposition square is used. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOffGammaExactReverseR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open CarterLiftWordBranchesR15 RadicalAverageTranslationR14
open CarterGammaWordMinimumR17 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterOppositionGammaFactorR24

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
  (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "H" => generated s
local notation "U" => offGamma C hBN hroot hgeo longest J rho T hT

include htwo hunramified hequal pin hproduct hcomm hG1 hG2 hirr hcusp hext hgen hminus in
theorem offGamma_averaged_reverse (w : H)
    (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (m : D.N) (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = U w) :
    ∀ f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho,
      theta (K := ℂ) (C.radical b J) (m : G)⁻¹
          (theta (K := ℂ) (C.radical b J) (m : G) f.val) =
        ((((Fintype.card F : ℚ) ^ C.coxeter.length (U w))⁻¹ : ℚ) : ℂ) • f.val := by
  let u := U w
  have hu := offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w
  have hui : C.imageSimple u⁻¹ J = J :=
    (congrArg (C.imageSimple u⁻¹) hu).symm.trans
      (CarterLongestConjugationR15.imageSimple_inv C u J)
  obtain ⟨k, n, alpha, S, hS0, hSk, hprod, hlen, hsub, hstep⟩ :=
    CarterGalleryWordR15.exists_word C (standardLongest C longest) J J hJ hJ u⁻¹ hui
  have htotal : C.coxeter.length (representativeWord n k) =
      ∑ j ∈ Finset.range k, C.coxeter.length (n j) := by
    rw [hprod]
    exact hlen
  have hdefect := CarterOriginalGalleryCoefficientR24.gallery_length_defect
    C longest J J hJ k n alpha S hS0 hsub hstep htotal u hu
  rw [hprod, inv_mul_cancel, C.coxeter.length_one, C.coxeter.length_inv] at hdefect
  have hD : CarterOriginalGalleryCoefficientR24.galleryDecrease C n u k =
      C.coxeter.length u := by omega
  let c : ℚ := ((Fintype.card F : ℚ) ^ C.coxeter.length u)⁻¹
  have hvalue := CarterOriginalGalleryCoefficientR24.raw_word_value
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J J hJ k n alpha S hS0 hsub hstep htotal u hu m hm rho hirr hcusp (by
      intro beta hbeta hp _
      exact transported_inverse_positive C hBN hroot hgeo longest J hJ rho T hT
        hext hgen hminus w hmax m hm beta hbeta hp)
  let A : D.N := representativeWord (fun j => C.lift (n j)) k
  have hA : QuotientGroup.mk' (D.B.subgroupOf D.N) A = u⁻¹ := by
    change QuotientGroup.mk' (D.B.subgroupOf D.N)
      (representativeWord (fun j => C.lift (n j)) k) = u⁻¹
    rw [lift_prefix_quotient, hprod]
  have hmi : QuotientGroup.mk' (D.B.subgroupOf D.N) m⁻¹ = u⁻¹ := by
    rw [map_inv, hm]
  intro f
  let rhoJ := transportedRho C J J (m : G)
    (inverse_levi_mem C hBN hroot J J u hu m hm) rho
  let g : standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ :=
    ⟨theta (K := ℂ) (C.radical b J) (m : G) f.val,
      full_theta_mem_lift C hBN hroot (standardGeometry C hgeo)
        J J hJ hJ u hu m hm rho f⟩
  have hadd := CarterAdditiveWordValueR15.additive_word_value C hBN hroot
    (standardGeometry C hgeo) hG1 hG2 J hJ k n S hS0 hsub
    (fun j hj => (hstep ⟨j, hj⟩).2.2.2) htotal rhoJ g 1 one_ne_zero
  have hmove := hvalue f
  rw [hS0, hD] at hmove
  have hword : theta (K := ℂ) (C.radical b (S k)) (A : G)
      (theta (K := ℂ) (C.radical b J) (m : G) f.val) =
      (c : ℂ) • theta (K := ℂ) (C.radical b (S k)) ((A : G) * (m : G)) f.val := by
    simpa only [rationalTheta, one_pow, Rat.cast_one, one_smul, A, lift_prefix_coe, c]
      using hadd.symm.trans hmove
  have hcomp : rationalTheta (K := ℂ) (C.radical b J) (A : G) 1
      (rationalTheta (K := ℂ) (C.radical b J) (m : G) 1 f.val) =
      rationalTheta (K := ℂ) (C.radical b J) ((A : G) * (m : G)) c f.val := by
    simpa only [rationalTheta, LinearMap.smul_apply, Rat.cast_one, one_smul, hSk] using hword
  have h := (CarterRepresentativeReplacementR16.comp_iff_of_quotient_eq C hBN hroot
    (standardGeometry C hgeo) J J hJ hJ u hu m hm rho f A m⁻¹
    (hA.trans hmi.symm) (C.radical b J) 1 1 c).mp hcomp
  simpa only [rationalTheta, LinearMap.smul_apply, Rat.cast_one, one_smul,
    Subgroup.coe_inv, inv_mul_cancel,
    CarterAdditiveWordValueR15.theta_one C (standardGeometry C hgeo) J hJ rho f, c, u] using h

variable (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
local notation "cs" => CarterGammaCoxeterSystemR18.system
  C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

include htwo hunramified hequal pin hproduct hcomm hG1 hG2 hirr hcusp hminus in
theorem exists_enumerated_reverse : ∃ word : List T,
    (cs).IsReduced word ∧ ((cs).rightInvSeq word).Nodup ∧
      (∀ t : H, t ∈ (cs).rightInvSeq word ↔ (cs).IsReflection t) ∧
      ∀ (m : D.N), QuotientGroup.mk' (D.B.subgroupOf D.N) m = U (wordElement s word) →
        ∀ f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho,
          theta (K := ℂ) (C.radical b J) (m : G)⁻¹
              (theta (K := ℂ) (C.radical b J) (m : G) f.val) =
            ((((Fintype.card F : ℚ) ^ C.coxeter.length (U (wordElement s word)))⁻¹ : ℚ) : ℂ) •
              f.val := by
  obtain ⟨word, hred, hnodup, hmem, hmax, _⟩ :=
    exists_enumerated_factor C hBN hroot hgeo longest J hJ rho T hT hext hgen hminus hlin
  refine ⟨word, hred, hnodup, hmem, ?_⟩
  intro m hm
  exact offGamma_averaged_reverse C hBN hroot hgeo longest htwo hunramified hequal pin
    hproduct hcomm hG1 hG2 J hJ rho hirr hcusp T hT hext hgen hminus
    (wordElement s word) hmax m hm

end Feit.CarterOffGammaExactReverseR24
