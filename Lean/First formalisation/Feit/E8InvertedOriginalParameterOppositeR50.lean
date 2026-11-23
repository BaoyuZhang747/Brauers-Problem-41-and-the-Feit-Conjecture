import Feit.E8InvertedOriginalOppositePairR50
import Feit.E8InvertedOriginalCentralTwistR50

/-! Same-parameter source wrapper for the original inverted opposite HC pair.
The actual central-duality homomorphism and its universal covariance derive
all three epsilon laws used by the native caller. The exact same cuspidal
source, positive specialization, opposition lift and selected chi are kept.
No separate epsilon period/action or pair/field outcome is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalParameterOppositeR50
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open CarterOppositionQuotientR24 CarterGammaCoxeterSystemR18 CarterGammaWordMinimumR17
open CarterOppositionRadicalExchangeR25
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 HeckeSameLabelSpecializationInputR28
open HeckePrescribedSplittingInputR28 CarterOriginalOppositeMatchedPairR29
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

variable {G : Type} [Group G] [Fintype G]
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups G} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (f : ℕ)
  (Aut : G2OriginalIsolatedOddR29.FieldRecognition F.phi f)
  (J : Finset I) (hJ : J ⊆ base.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hminus : ∀ i : I, P.root (C.act C.longest i) = -P.root i)
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C
    (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J
      rho) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J rho, NonnegativeCombination T q)
  (hBA : BrauerRealisationInput (Ambient F.phi))
  {V0 : Type*} [AddCommGroup V0] [Module (RatFunc ℂ) V0]
  [FiniteDimensional (RatFunc ℂ) V0] [Nontrivial V0]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "choices" => allBaseChoices C
local notation "longest" => standardLongest C (choices)
local notation "n" => C.lift (opposition C (longest) J)
local notation "hn" => C.lift_quotient (opposition C (longest) J)
local notation "hnorm" => lift_normalizes_levi C (longest) J hJ hminus (hBN) (root) n hn
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "W0" => generated (simple C (hBN) (root) (hg) (choices) J rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (choices) J rho T hT hlin
local notation "cs" => system C (hBN) (root) (hg) (choices) J hJ rho T hT hlin hextreme hgen

include Aut hconnected hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hBA in
/-- Same positive specialization and original corrected lower lift yield the
full-actor opposite pair, with the literal cuspidal source field. -/
theorem exists_original_parameter_opposite_pair
    (heven : Even f) (hq : Fintype.card k = p ^ f)
    (hsquareN : (n : G)^2 ∈ C.levi J)
    (hproper : C.parabolic base J < ⊤)
    {Parameter : Type*} [Group Parameter]
    (m : ℕ) (hm : m ∣ p+1)
    (duality : Parameter →* (C.levi J →* ℂˣ)) (s : Parameter)
    (hs : s^m=1)
    (sigma : Parameter →* Parameter) (hsigma : sigma s=s^p)
    (hFpCov : ∀ t : Parameter, ∀ l : C.levi J,
      duality (sigma t) l=duality t
        (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l))
    (w0 wI : MulAut Parameter) (hambient : w0 s=s⁻¹) (hleviFix : wI s=s)
    (hNCov : ∀ t : Parameter, ∀ l : C.levi J,
      duality ((w0*wI) t) l=duality t
        (CoinducedAutomorphismTransportR13.subgroupEquiv
          (MulAut.conj (n : G)) (C.levi J) (C.levi J)
          (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm)) l))
    (unipotent : OrdinaryIrreducibleCharacter (C.levi J))
    (htwist : ∀ l, rho.character l=(duality s l : ℂ)*unipotent.character l)
    (huFp : ∀ l : C.levi J,
      unipotent.character (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l)=unipotent.character l)
    (huN : ∀ l : C.levi J, unipotent.character (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj (n : G)) (C.levi J) (C.levi J)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm)) l)=unipotent.character l)
    (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
      (geo) (hBN) (root))
    (hBH : BrauerRealisationInput (carrier F.phi (C.levi J) (n : G)))
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (choices)
      J hJ rho T hT hlin A param)
    (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    (hparam : ∀ i, param i = (Fintype.card k : ℚ) ^ a i)
    (hscope : WeylParameterScope (cs) (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput (cs) (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (sqrtq : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V0 × B))
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) ≃ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (CoxeterHeckePresentationR2.generator ℂ M
      (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i)
    (chi : Irr G) (v : OrdinaryIrreducibleCharacter W0)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base J)) (Z)).character
        (chi : G → ℂ) ≠ 0)
    (hScope : SourceScope (cs) a (Fintype.card k : ℝ) sqrtq)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.realization.representation R)
      a Phi (Fintype.card k : ℝ) sqrtq
      ((CarterGammaWholeIsotypicScalarR28.postcomposition R chi.realization.representation).comp
        Psi.toAlgHom))
    (hWall : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ)),
      (∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l) →
      ∃ (S0 : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ),
        CanonicalWallNormalization C (hBN) (root) (hg) (choices) J hJ rho
          F.phi (n : G) Xi T hT A param S0 alpha)
    (hLongest : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ)),
      (∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l) →
      ∀ l : List T, (cs).IsReduced l →
      (∀ w : W0, (cs).length w ≤ (cs).length ((cs).wordProd l)) →
      ∃ (Slong : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C (hBN) (root) (hg) (choices) J hJ rho
          F.phi (n : G) Xi T hT A param l Slong along) :
    ∃ Q : CyclotomicMatchedPairRealization G chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=characterField rho.character := by
  have hepsilon := E8InvertedOriginalCentralTwistR50.original_twist_period
    (L := C.levi J) duality s m hs
  have hFp := E8InvertedOriginalCentralTwistR50.original_twist_positive_field
    F.phi (C.levi J) (F.levi_map J) duality s p sigma hsigma hFpCov
  have hN := E8InvertedOriginalCentralTwistR50.original_twist_opposition
    (C.levi J) (n : G) (hnorm) duality s w0 wI hambient hleviFix hNCov
  exact E8InvertedOriginalOppositePairR50.exists_original_opposite_pair
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (f := f) (Aut := Aut) (J := J) (hJ := hJ) (rho := rho)
    (hirr := hirr) (hcusp := hcusp) (hminus := hminus)
    (T := T) (hT := hT) (hlin := hlin) (hextreme := hextreme) (hgen := hgen)
    (hBA := hBA) heven hq hsquareN hproper m hm (duality s) hepsilon
    unipotent htwist hFp hN huFp huN hinput hBH A param hfamily
    a ha hparam hscope hsplit fieldInput sqrtq Phi Psi hPsi chi v hocc
    hScope hOne hPositive hWall hLongest

set_option pp.maxSteps 20000 in
#check exists_original_parameter_opposite_pair
end Feit.E8InvertedOriginalParameterOppositeR50
