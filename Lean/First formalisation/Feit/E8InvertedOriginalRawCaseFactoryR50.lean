import Feit.E8InvertedOriginalSeriesMatchedR50
import Feit.E8InvertedOriginalParabolicProperR50

/-! An actual source-data factory for each original inverted-split HC case.
The fields below are exactly the retained authentic original geometric,
central-duality, normalized-full-Hecke and same-label specialization data.
They contain no matched pair, extension, field containment or properness
outcome. Properness is derived from the SAME nonempty relative simple family.
The opposite lift square and the matched result are already native downstream.
The precise source application must identify every supplied datum with its
original support; this theorem does not certify an arbitrary source package.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalRawCaseFactoryR50
open E8InvertedOriginalSeriesMatchedR50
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

theorem original_raw_case {G : Type} [Group G] [Fintype G]
      {I X Y : Type} [fintypeI : Fintype I]
      [addX : AddCommGroup X] [moduleX : Module ℚ X] [addY : AddCommGroup Y] [moduleY : Module ℚ Y]
      {P : RootPairing I ℚ X Y} [crystallographic : P.IsCrystallographic] [reduced : P.IsReduced]
      {base : P.Base} {D : BNSubgroups G} (C : RootCoordinates P base D)
      {p : ℕ} (hstruct : StructuralDomain C p)
      (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
      (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
      (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
      (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
      (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
      {k : Type} [fieldk : Field k] [fintypek : Fintype k] {pin : SplitFieldPinning C k}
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
      {V0 : Type} [addV0 : AddCommGroup V0] [moduleV0 : Module (RatFunc ℂ) V0]
      [finiteV0 : FiniteDimensional (RatFunc ℂ) V0] [nontrivialV0 : Nontrivial V0]
      {B : Type} [ringB : Ring B] [algebraB : Algebra (RatFunc ℂ) B]

        (heven : Even f) (hq : Fintype.card k = p ^ f)
        (hne : T.Nonempty)
        {Parameter : Type} [groupParameter : Group Parameter]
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
              (MulAut.conj ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G)) (C.levi J) (C.levi J)
              (Subgroup.mem_normalizer_iff_map_conj_eq.mp ((lift_normalizes_levi C ((standardLongest C ((allBaseChoices C)))) J hJ hminus ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) (C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) (C.lift_quotient (opposition C ((standardLongest C ((allBaseChoices C)))) J))))) l))
        (unipotent : OrdinaryIrreducibleCharacter (C.levi J))
        (htwist : ∀ l, rho.character l=(duality s l : ℂ)*unipotent.character l)
        (huFp : ∀ l : C.levi J,
          unipotent.character (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l)=unipotent.character l)
        (huN : ∀ l : C.levi J, unipotent.character (CoinducedAutomorphismTransportR13.subgroupEquiv
          (MulAut.conj ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G)) (C.levi J) (C.levi J)
            (Subgroup.mem_normalizer_iff_map_conj_eq.mp ((lift_normalizes_levi C ((standardLongest C ((allBaseChoices C)))) J hJ hminus ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) (C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) (C.lift_quotient (opposition C ((standardLongest C ((allBaseChoices C)))) J))))) l)=unipotent.character l)
        (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
          ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)))
        (hBH : BrauerRealisationInput (carrier F.phi (C.levi J) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G)))
        (A : T → IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho)) (param : T → ℚ)
        (hfamily : NormalizedSupportedFamily C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C))
          J hJ rho T hT hlin A param)
        (a : T → ℕ) (ha : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
      C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin) i j) → a i = a j)
        (hparam : ∀ i, param i = (Fintype.card k : ℚ) ^ a i)
        (hscope : WeylParameterScope ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)) (Fintype.card k) a param)
        (hsplit : PrescribedSplittingInput ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)) (Fintype.card k) a param)
        (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
        (sqrtq : ℝ)
        (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) (CarterGammaCoxeterPresentationR17.matrix
      C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin)
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
              (Module.End (RatFunc ℂ) V0 × B))
        (Psi : CoxeterHeckePresentationR2.Algebra ℂ (CarterGammaCoxeterPresentationR17.matrix
      C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin)
          (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) ≃ₐ[ℂ] IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho))
        (hPsi : ∀ i, Psi (CoxeterHeckePresentationR2.generator ℂ (CarterGammaCoxeterPresentationR17.matrix
      C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin)
          (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i)
        (chi : Irr G) (v : OrdinaryIrreducibleCharacter (generated (simple C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT)))
        (hocc : characterInnerProduct
          (Representation.ind (Subgroup.subtype (C.parabolic base J)) ((standardInflated C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho))).character
            (chi : G → ℂ) ≠ 0)
        (hScope : SourceScope ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)) a (Fintype.card k : ℝ) sqrtq)
        (hOne : AtOneLabelInput a Phi ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)) v)
        (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.realization.representation (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho))
          a Phi (Fintype.card k : ℝ) sqrtq
          ((CarterGammaWholeIsotypicScalarR28.postcomposition (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho) chi.realization.representation).comp
            Psi.toAlgHom))
        (hWall : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi J) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G)) (Fin d → ℂ)),
          (∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G) l) = rho l) →
          ∃ (S0 : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ),
            CanonicalWallNormalization C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho
              F.phi ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G) Xi T hT A param S0 alpha)
        (hLongest : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi J) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G)) (Fin d → ℂ)),
          (∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G) l) = rho l) →
          ∀ l : List T, ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)).IsReduced l →
          (∀ w : (generated (simple C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT)), ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)).length w ≤ ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)).length (((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho T hT hlin hextreme hgen)).wordProd l)) →
          ∃ (Slong : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (along : ℂ),
            CanonicalLongestNormalization C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J hJ rho
              F.phi ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) J)) : G) Xi T hT A param l Slong along) :
          RawOppositeCase G (characterField rho.character) chi := by
  have hproper : C.parabolic base J < ⊤ :=
    E8InvertedOriginalParabolicProperR50.original_parabolic_proper
      C (And.left (And.right (And.right (And.right (And.right hstruct)))))
      (hproduct hstruct) (hroot hstruct) (original_geometry C hstruct hroot hlevi)
      (allBaseChoices C) pin J hJ rho T hT hne
  exact @RawOppositeCase.mk G inferInstance inferInstance
    I X Y fintypeI addX moduleX addY moduleY P crystallographic reduced base D C p
    hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
    k fieldk fintypek pin F f Aut J hJ d rho hirr hcusp hminus T hT hlin hextreme hgen
    hBA V0 addV0 moduleV0 finiteV0 nontrivialV0 B ringB algebraB heven hq hproper
    Parameter groupParameter m hm duality s hs sigma hsigma hFpCov w0 wI hambient
    hleviFix hNCov unipotent htwist huFp huN hinput hBH A param hfamily a ha hparam
    hscope hsplit fieldInput sqrtq Phi Psi hPsi chi v hocc hScope hOne hPositive
    hWall hLongest

set_option pp.maxSteps 20000 in
#check original_raw_case
end Feit.E8InvertedOriginalRawCaseFactoryR50
