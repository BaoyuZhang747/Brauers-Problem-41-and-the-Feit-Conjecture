import Feit.CyclicLiftSourceHermitianR25
import Feit.CarterOffGammaRawNormR25

/-! The off-Gamma raw norm for the SAME chosen extension's invariant form.
The actual coinduced functions and raw operator are retained. No equality
between the Xi-averaged form and the rho-averaged form is asserted. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterExtensionOffGammaRawNormR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open RadicalAverageTranslationR14 CarterReducedRawValueR25
open CarterGammaWordMinimumR17 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterOppositionGammaFactorR24 CarterOffGammaRawNormR25
open FiniteFunctionHermitianAverageR25 FiniteRightCosetPairingR25
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

variable (geom : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (phi : MulAut G) (n : G)

local instance carrierFintype : Fintype (carrier phi (C.levi J) n) := Fintype.ofFinite _

variable (Xi : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom phi (C.levi J) n l) = rho l)

def sourceView (f : standardInducedSpace C geom J hJ rho) :
    Representation.coindV (C.parabolic b J).subtype
      (Xi.comp ((lowerHom phi (C.levi J) n).comp (geom.full J hJ).projection)) := by
  refine ⟨f.val, ?_⟩
  intro p x
  change f.val ((p : G) * x) = Xi (lowerHom phi (C.levi J) n
    ((geom.full J hJ).projection p)) (f.val x)
  have hr := congrArg (fun tau : Representation ℂ (C.levi J) (Fin d → ℂ) =>
    tau ((geom.full J hJ).projection p))
    (CyclicLiftSourceHermitianR25.restriction_eq phi (C.levi J) n Xi rho hext)
  change Xi (lowerHom phi (C.levi J) n ((geom.full J hJ).projection p)) =
    rho ((geom.full J hJ).projection p) at hr
  rw [hr]
  exact f.property p x

def transportedView (m : G)
    (hm : ∀ l : C.levi J, (MulAut.conj m⁻¹) (l : G) ∈ C.levi J)
    (f : standardInducedSpace C geom J hJ (transportedRho C J J m hm rho)) :
    Representation.coindV (C.parabolic b J).subtype
      (Xi.comp ((lowerHom phi (C.levi J) n).comp
        ((conjugateLeviMap C J J m hm).comp (geom.full J hJ).projection))) := by
  refine ⟨f.val, ?_⟩
  intro p x
  change f.val ((p : G) * x) = Xi (lowerHom phi (C.levi J) n
    (conjugateLeviMap C J J m hm ((geom.full J hJ).projection p))) (f.val x)
  have hr := congrArg (fun tau : Representation ℂ (C.levi J) (Fin d → ℂ) =>
    tau (conjugateLeviMap C J J m hm ((geom.full J hJ).projection p)))
    (CyclicLiftSourceHermitianR25.restriction_eq phi (C.levi J) n Xi rho hext)
  change Xi (lowerHom phi (C.levi J) n
    (conjugateLeviMap C J J m hm ((geom.full J hJ).projection p))) =
    rho (conjugateLeviMap C J J m hm ((geom.full J hJ).projection p)) at hr
  rw [hr]
  exact f.property p x

def extensionPair (f g : standardInducedSpace C geom J hJ rho) : ℂ :=
  inducedPair (C.parabolic b J) Xi
    ((lowerHom phi (C.levi J) n).comp (geom.full J hJ).projection)
    (sourceView C geom J hJ rho phi n Xi hext f)
    (sourceView C geom J hJ rho phi n Xi hext g)

def transportedExtensionPair (m : G)
    (hm : ∀ l : C.levi J, (MulAut.conj m⁻¹) (l : G) ∈ C.levi J)
    (f g : standardInducedSpace C geom J hJ (transportedRho C J J m hm rho)) : ℂ :=
  inducedPair (C.parabolic b J) Xi
    ((lowerHom phi (C.levi J) n).comp
      ((conjugateLeviMap C J J m hm).comp (geom.full J hJ).projection))
    (transportedView C geom J hJ rho phi n Xi hext m hm f)
    (transportedView C geom J hJ rho phi n Xi hext m hm g)

theorem extensionPair_value (f g : standardInducedSpace C geom J hJ rho) :
    extensionPair C geom J hJ rho phi n Xi hext f g =
      (Nat.card (C.parabolic b J) : ℂ)⁻¹ * finitePair (fun a => Xi a) f.val g.val :=
  inducedPair_eq_inv_mul_finitePair (C.parabolic b J) Xi _ _ _

theorem transportedExtensionPair_value (m : G)
    (hm : ∀ l : C.levi J, (MulAut.conj m⁻¹) (l : G) ∈ C.levi J)
    (f g : standardInducedSpace C geom J hJ (transportedRho C J J m hm rho)) :
    transportedExtensionPair C geom J hJ rho phi n Xi hext m hm f g =
      (Nat.card (C.parabolic b J) : ℂ)⁻¹ * finitePair (fun a => Xi a) f.val g.val :=
  inducedPair_eq_inv_mul_finitePair (C.parabolic b J) Xi _ _ _

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
  (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "H" => generated s
local notation "U" => offGamma C hBN hroot hgeo longest J rho T hT
local notation "geom0" => standardGeometry C hgeo

include htwo hunramified hequal hcomm hG2 hirr hcusp hextreme hgen in
theorem offGamma_extension_raw_norm (w : H)
    (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (m : D.N) (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = U w)
    (f g : standardInducedSpace C geom0 J hJ rho) :
    let hu := offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w
    let hn := inverse_levi_mem C hBN hroot J J (U w) hu m hm
    transportedExtensionPair C geom0 J hJ rho phi n Xi hext (m : G) hn
        (rawForward C hBN hroot geom0 pin hproduct hG1 J hJ rho (U w) hu m hm f)
        (rawForward C hBN hroot geom0 pin hproduct hG1 J hJ rho (U w) hu m hm g) =
      ((Fintype.card F ^ C.coxeter.length (U w) : ℕ) : ℂ) *
        extensionPair C geom0 J hJ rho phi n Xi hext f g := by
  dsimp only
  let u := U w
  let c : ℂ := ((Fintype.card F ^ C.coxeter.length u : ℕ) : ℂ)
  let hu := offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w
  let hn := inverse_levi_mem C hBN hroot J J u hu m hm
  let rhoJ := transportedRho C J J (m : G) hn rho
  let gR := rawForward C hBN hroot geom0 pin hproduct hG1 J hJ rho u hu m hm g
  have hui : C.imageSimple u⁻¹ J = J :=
    (congrArg (C.imageSimple u⁻¹) hu).symm.trans
      (CarterLongestConjugationR15.imageSimple_inv C u J)
  have hmi : QuotientGroup.mk' (D.B.subgroupOf D.N) m⁻¹ = u⁻¹ := by rw [map_inv, hm]
  have hforward := rawSum_reduced_value C pin hproduct hG1 geom0
    J J hJ hJ u hu m hm rho f
  have hback0 := rawSum_reduced_value C pin hproduct hG1 geom0
    J J hJ hJ u⁻¹ hui m⁻¹ hmi rhoJ gR
  have hback : rawSum (C.reducedU J u⁻¹) (m : G)⁻¹ gR.val =
      c • theta (K := ℂ) (C.radical b J) (m : G)⁻¹ gR.val := by
    simpa only [Subgroup.coe_inv, C.coxeter.length_inv] using hback0
  have hadj := theta_adjoint_of_invariant (fun a => Xi a) (C.radical b J)
    (m : G) f.val gR.val
    (CarterOriginalAveragesR15.original_coind_left_invariant C geom0 J hJ rho f)
    (CarterOriginalAveragesR15.original_coind_left_invariant C geom0 J hJ rhoJ gR)
  have hreverse := CarterOffGammaRawReverseValueR25.offGamma_raw_reverse
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J hJ rho hirr hcusp T hT hextreme hgen hminus w hmax m hm g
  have hpair : finitePair (fun a => Xi a)
      (rawSum (C.reducedU J u) (m : G) f.val) gR.val =
        c * finitePair (fun a => Xi a) f.val g.val := by
    rw [hforward, finitePair_smul_left, map_natCast, hadj]
    rw [← finitePair_smul_right, ← hback]
    change finitePair (fun a => Xi a) f.val
      (rawSum (C.reducedU J u⁻¹) (m : G)⁻¹
        (rawSum (C.reducedU J u) (m : G) g.val)) = _
    rw [hreverse, finitePair_smul_right]
  rw [transportedExtensionPair_value, extensionPair_value]
  change (Nat.card (C.parabolic b J) : ℂ)⁻¹ *
    finitePair (fun a => Xi a) (rawSum (C.reducedU J u) (m : G) f.val) gR.val =
      c * ((Nat.card (C.parabolic b J) : ℂ)⁻¹ * finitePair (fun a => Xi a) f.val g.val)
  rw [hpair]
  ring

end Feit.CarterExtensionOffGammaRawNormR25
