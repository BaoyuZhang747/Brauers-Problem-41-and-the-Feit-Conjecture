import Feit.CarterSameLeviThetaPairingR25
import Feit.CarterOffGammaRawReverseValueR25

/-! The literal off-Gamma reduced sum has norm multiplier q^length(u) for
the actual moving induced spaces, using the SAME original source form.
The full Gamma Hecke-square and extension/source-intertwiner remain separate. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOffGammaRawNormR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open RadicalAverageTranslationR14 CarterReducedRawValueR25
open CarterGammaWordMinimumR17 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterOppositionGammaFactorR24 CarterSameLeviThetaPairingR25
open FiniteFunctionHermitianAverageR25

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

def rawForward {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (geom : StandardLeviSplits C)
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hG1 : FullToReducedGeometry C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (u : D.W) (hu : C.imageSimple u J = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = u)
    (f : standardInducedSpace C geom J hJ rho) :
    standardInducedSpace C geom J hJ
      (transportedRho C J J (m : G) (inverse_levi_mem C hBN hroot J J u hu m hm) rho) := by
  refine ⟨rawSum (C.reducedU J u) (m : G) f.val, ?_⟩
  rw [rawSum_reduced_value C pin hproduct hG1 geom J J hJ hJ u hu m hm rho f]
  exact Submodule.smul_mem _ _
    (full_theta_mem_lift C hBN hroot geom J J hJ hJ u hu m hm rho f)

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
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
local notation "geom" => standardGeometry C hgeo

include htwo hunramified hequal hcomm hG2 hirr hcusp hext hgen in
theorem offGamma_raw_norm (w : H)
    (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (m : D.N) (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = U w)
    (f g : standardInducedSpace C geom J hJ rho) :
    let hu := offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w
    let hn := inverse_levi_mem C hBN hroot J J (U w) hu m hm
    transportedPair C geom J hJ rho (m : G) hn
        (rawForward C hBN hroot geom pin hproduct hG1 J hJ rho (U w) hu m hm f)
        (rawForward C hBN hroot geom pin hproduct hG1 J hJ rho (U w) hu m hm g) =
      ((Fintype.card F ^ C.coxeter.length (U w) : ℕ) : ℂ) *
        sourcePair C geom J hJ rho f g := by
  dsimp only
  let u := U w
  let c : ℂ := ((Fintype.card F ^ C.coxeter.length u : ℕ) : ℂ)
  let hu := offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w
  let hn := inverse_levi_mem C hBN hroot J J u hu m hm
  let rhoJ := transportedRho C J J (m : G) hn rho
  let gR := rawForward C hBN hroot geom pin hproduct hG1 J hJ rho u hu m hm g
  have hui : C.imageSimple u⁻¹ J = J :=
    (congrArg (C.imageSimple u⁻¹) hu).symm.trans
      (CarterLongestConjugationR15.imageSimple_inv C u J)
  have hmi : QuotientGroup.mk' (D.B.subgroupOf D.N) m⁻¹ = u⁻¹ := by rw [map_inv, hm]
  have hforward := rawSum_reduced_value C pin hproduct hG1 geom
    J J hJ hJ u hu m hm rho f
  have hback0 := rawSum_reduced_value C pin hproduct hG1 geom
    J J hJ hJ u⁻¹ hui m⁻¹ hmi rhoJ gR
  have hback : rawSum (C.reducedU J u⁻¹) (m : G)⁻¹ gR.val =
      c • theta (K := ℂ) (C.radical b J) (m : G)⁻¹ gR.val := by
    simpa only [Subgroup.coe_inv, C.coxeter.length_inv] using hback0
  have hadj0 := CarterSameLeviThetaPairingR25.theta_adjoint
    C geom J hJ rho hBN hroot u hu m hm f gR
  rw [transportedPair_value, sourcePair_value, thetaForward_value,
    thetaBackward_value] at hadj0
  have hPc : (Nat.card (C.parabolic b J) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hadj := mul_left_cancel₀ hPc hadj0
  have hreverse := CarterOffGammaRawReverseValueR25.offGamma_raw_reverse
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J hJ rho hirr hcusp T hT hext hgen hminus w hmax m hm g
  have hpair : finitePair (fun l => rho l)
      (rawSum (C.reducedU J u) (m : G) f.val) gR.val =
        c * finitePair (fun l => rho l) f.val g.val := by
    rw [hforward, finitePair_smul_left, map_natCast, hadj]
    rw [← finitePair_smul_right, ← hback]
    change finitePair (fun l => rho l) f.val
      (rawSum (C.reducedU J u⁻¹) (m : G)⁻¹
        (rawSum (C.reducedU J u) (m : G) g.val)) = _
    rw [hreverse, finitePair_smul_right]
  rw [transportedPair_value, sourcePair_value]
  change (Nat.card (C.parabolic b J) : ℂ)⁻¹ *
    finitePair (fun l => rho l) (rawSum (C.reducedU J u) (m : G) f.val) gR.val =
      c * ((Nat.card (C.parabolic b J) : ℂ)⁻¹ * finitePair (fun l => rho l) f.val g.val)
  rw [hpair]
  ring

end Feit.CarterOffGammaRawNormR25
