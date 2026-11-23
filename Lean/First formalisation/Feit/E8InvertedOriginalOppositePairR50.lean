import Feit.E8InvertedOriginalSourceFixityR50
import Feit.E8InvertedOppositeFullActorReuseR50

/-! Original E8 inverted-split HC consumer, generic over the actual cuspidal
Levi support. The two inversions construct Xi, and the SAME positive Hecke
specialization supplies the constituent field and R29 square-q opposite pair.
No toral/order-three/G2 source facts are imported as mathematical premises.
Full positive-field recognition and exact original geometry/normalization
remain explicit established dictionaries; all extension/pair/field conclusions
are constructed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalOppositePairR50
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
theorem exists_original_opposite_pair
    (heven : Even f) (hq : Fintype.card k = p ^ f)
    (hsquareN : (n : G)^2 ∈ C.levi J)
    (hproper : C.parabolic base J < ⊤)
    (m : ℕ) (hm : m ∣ p+1) (epsilon : C.levi J →* ℂˣ)
    (hepsilon : epsilon^m=1)
    (unipotent : OrdinaryIrreducibleCharacter (C.levi J))
    (htwist : ∀ l, rho.character l=(epsilon l : ℂ)*unipotent.character l)
    (hFp : ∀ l : C.levi J,
      epsilon (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l)=epsilon l^p)
    (hN : ∀ l : C.levi J, epsilon (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj (n : G)) (C.levi J) (C.levi J)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm)) l)=(epsilon l)⁻¹)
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
  classical
  letI : IsIrreducible rho := hirr
  have hsquare : IsSquare (Fintype.card k) := by
    obtain ⟨e, he⟩ := heven
    refine ⟨p^e, ?_⟩
    rw [hq, he, pow_add]
  have hfix : F.phi (n : G)=(n : G) :=
    F.fixes_representatives (opposition C (longest) J)
  have hpow := E8InvertedOriginalSourceFixityR50.original_even_lift_power
    (C.levi J) (n : G) f heven hsquareN
  obtain ⟨Xi, hext⟩ := E8InvertedOriginalSourceFixityR50.exists_original_lower_extension
    F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
    f heven Aut.order hfix hsquareN p m hm epsilon hepsilon
    unipotent ⟨d,rho,hirr⟩ htwist hFp hN huFp huN
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic base J)) (Z)).character =
      (R).character := Representation.char_iso (FiniteIndexInductionEquiv.equiv (C.parabolic base J) (Z))
  have hoc : characterInnerProduct (chi : G → ℂ) (R).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]; exact hocc
  have hparams : (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
      (param i : (⊥ : IntermediateField ℚ ℂ))) =
      (fun i : T => ((Fintype.card k : ℝ) : ℂ) ^ a i) := by
    funext i
    change (param i : ℂ) = ((Fintype.card k : ℝ) : ℂ) ^ a i
    rw [hparam]
    norm_cast
  have hfld := CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (choices) J hJ rho T hT hlin
    A param hfamily (cs) a hscope hsplit fieldInput (Or.inl hsquare)
  rw [hparams] at hfld
  have hfield := (hfld Psi hPsi chi hoc).2
  have hoc' : characterInnerProduct (R).character chi.realization.representation.character ≠ 0 := by
    change characterInnerProduct (R).character chi.realization.character ≠ 0
    rw [Irr.realization_character, ← hind]; exact hocc
  obtain ⟨S0, alpha, hWallXi⟩ := hWall Xi hext
  obtain ⟨weight, c, _hw, _hconj, _hz, _hc, _hrational, hSquare⟩ :=
    CarterOriginalOppositeMatchedPairR29.exists_opposite_pair (V := V0) (B := B)
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ rho hirr hcusp hminus n hn Xi hext hinput
      (hconnected.whole J hJ d rho hirr hcusp) T hT hlin hextreme hgen hBA hBH
      A param S0 alpha hWallXi a ha hparam sqrtq Phi Psi.toAlgHom hPsi
      chi.realization v hoc' hScope hOne hPositive (hLongest Xi hext)
  obtain ⟨Q,hQ⟩ := E8InvertedOppositeFullActorReuseR50.matched_of_extension
    F.phi f Aut (C.levi J) (n : G) (F.levi_map J) (hnorm) hfix hpow
    ⟨d,rho,hirr⟩ Xi hext chi hBA hBH
    (hSquare hsquare f heven Aut.order hfix hpow)
    (G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot F.phi f Aut)
    (G2SplitOriginalGeometryR31.center_eq_bot F.phi f Aut)
    (lt_of_le_of_lt le_sup_left hproper) hfield
  exact ⟨Q,hQ⟩

#check exists_original_opposite_pair
end Feit.E8InvertedOriginalOppositePairR50
