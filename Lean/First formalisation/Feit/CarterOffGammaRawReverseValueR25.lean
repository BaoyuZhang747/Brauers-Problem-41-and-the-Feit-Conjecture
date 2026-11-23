import Feit.CarterReducedRawValueR25

/-! The literal reduced-subgroup sums for the original off-Gamma factor have
reverse product q^length(u). The forward average lands in its actual transported
source; no source-character fixedness, adjoint, or full-opposition scalar is used. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOffGammaRawReverseValueR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open RadicalAverageTranslationR14 CarterReducedRawValueR25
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
theorem offGamma_raw_reverse (w : H)
    (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (m : D.N) (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = U w) :
    ∀ f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho,
      rawSum (C.reducedU J (U w)⁻¹) (m : G)⁻¹
          (rawSum (C.reducedU J (U w)) (m : G) f.val) =
        ((Fintype.card F ^ C.coxeter.length (U w) : ℕ) : ℂ) • f.val := by
  let u := U w
  let c : ℂ := ((Fintype.card F ^ C.coxeter.length u : ℕ) : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have hu := offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w
  have hui : C.imageSimple u⁻¹ J = J :=
    (congrArg (C.imageSimple u⁻¹) hu).symm.trans
      (CarterLongestConjugationR15.imageSimple_inv C u J)
  have hmi : QuotientGroup.mk' (D.B.subgroupOf D.N) m⁻¹ = u⁻¹ := by
    rw [map_inv, hm]
  have hcast :
      ((((Fintype.card F : ℚ) ^ C.coxeter.length u)⁻¹ : ℚ) : ℂ) = c⁻¹ := by
    simp only [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, c, Nat.cast_pow]
  intro f
  let rhoJ := transportedRho C J J (m : G)
    (inverse_levi_mem C hBN hroot J J u hu m hm) rho
  let g : standardInducedSpace C (standardGeometry C hgeo) J hJ rhoJ :=
    ⟨theta (K := ℂ) (C.radical b J) (m : G) f.val,
      full_theta_mem_lift C hBN hroot (standardGeometry C hgeo)
        J J hJ hJ u hu m hm rho f⟩
  have hforward := rawSum_reduced_value C pin hproduct hG1
    (standardGeometry C hgeo) J J hJ hJ u hu m hm rho f
  have hback0 := rawSum_reduced_value C pin hproduct hG1
    (standardGeometry C hgeo) J J hJ hJ u⁻¹ hui m⁻¹ hmi rhoJ g
  have hback : rawSum (C.reducedU J u⁻¹) (m : G)⁻¹
        (theta (K := ℂ) (C.radical b J) (m : G) f.val) =
      c • theta (K := ℂ) (C.radical b J) (m : G)⁻¹
        (theta (K := ℂ) (C.radical b J) (m : G) f.val) := by
    simpa only [Subgroup.coe_inv, C.coxeter.length_inv] using hback0
  have hreverse := CarterOffGammaExactReverseR24.offGamma_averaged_reverse
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J hJ rho hirr hcusp T hT hext hgen hminus w hmax m hm f
  change rawSum (C.reducedU J u⁻¹) (m : G)⁻¹
    (rawSum (C.reducedU J u) (m : G) f.val) = c • f.val
  rw [hforward, map_smul, hback, hreverse, hcast]
  simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  rfl

variable (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
local notation "cs" => CarterGammaCoxeterSystemR18.system
  C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

include htwo hunramified hequal pin hproduct hcomm hG1 hG2 hirr hcusp hminus in
theorem exists_enumerated_raw_reverse : ∃ word : List T,
    (cs).IsReduced word ∧ ((cs).rightInvSeq word).Nodup ∧
      (∀ t : H, t ∈ (cs).rightInvSeq word ↔ (cs).IsReflection t) ∧
      ∀ (m : D.N), QuotientGroup.mk' (D.B.subgroupOf D.N) m = U (wordElement s word) →
        ∀ f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho,
          rawSum (C.reducedU J (U (wordElement s word))⁻¹) (m : G)⁻¹
              (rawSum (C.reducedU J (U (wordElement s word))) (m : G) f.val) =
            ((Fintype.card F ^ C.coxeter.length (U (wordElement s word)) : ℕ) : ℂ) •
              f.val := by
  obtain ⟨word, hred, hnodup, hmem, hmax, _⟩ :=
    exists_enumerated_factor C hBN hroot hgeo longest J hJ rho T hT hext hgen hminus hlin
  refine ⟨word, hred, hnodup, hmem, ?_⟩
  intro m hm
  exact offGamma_raw_reverse C hBN hroot hgeo longest htwo hunramified hequal pin
    hproduct hcomm hG1 hG2 J hJ rho hirr hcusp T hT hext hgen hminus
    (wordElement s word) hmax m hm

end Feit.CarterOffGammaRawReverseValueR25
