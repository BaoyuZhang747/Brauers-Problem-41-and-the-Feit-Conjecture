import Feit.CarterOriginalOppositeConstituentR28
import Feit.CarterOppositionRootCountR28
import Feit.CyclicLiftOppositeMatchedPairR28
import Feit.OppositeRationalHalfPowerR29

/-! The original opposite-pair conclusion, retaining the literal positive-root
count, integral weighted scalar, arbitrary prescribed Xi and the same lift n.
The rationality hypothesis and square-q corollary allow negative exponents.
The actual extension is fixed before coefficient actions, quotient lines and
the fixed Brauer models used by the matched-pair tail. No new cited input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalOppositeMatchedPairR29
open CyclicAutomorphismAmbient CyclicLiftQuotientR14

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open OppositeRationalHalfPowerR29

section Conclusion
variable {G : Type*} [Group G] [Fintype G]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))
  (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
  (lam : OrdinaryIrreducibleCharacter L)
  (Xi : Representation ℂ (carrier phi L n) (Fin lam.dimension → ℂ))
  (hext : ∀ l : L, Xi (CyclicLiftSourceTransportR14.lowerHom phi L n l) = lam.representation l)
  (chi : OrdinaryIrreducibleCharacter G)
  (hBA : BrauerRealisationInput (Ambient phi))
  (hBH : BrauerRealisationInput (carrier phi L n))

/-- An output proposition; it is never used as an assumed background input. -/
def ExtensionConclusion : Prop :=
  letI := lowerNormal phi L n hL hn
  ∃ (E : Representation ℂ (Ambient phi) (Fin chi.dimension → ℂ))
    (hEirr : Representation.IsIrreducible E),
    (∀ g, E (SemidirectProduct.inl g) = chi.representation g) ∧
    (∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
      FixesFieldInCyclotomicClosure lam.field tau →
      FixesFieldInCyclotomicClosure chi.field tau →
      ∃ nu : carrier phi L n ⧸ (CyclicLiftGeometryR14.lower phi L).subgroupOf
          (carrier phi L n) →* ℂˣ,
        Irr.galoisConjugate hBA tau
          (CyclicLiftOppositeMatchedPairR28.upperCharacter phi chi E hEirr) =
          (CyclicLiftOppositeMatchedPairR28.upperCharacter phi chi E hEirr).twist
            ((transportedLine phi L n hL hn r horder hfix hpow nu).comp
              (QuotientGroup.mk' (normal phi))) ∧
        Irr.galoisConjugate hBH tau
          (CyclicLiftOppositeMatchedPairR28.lowerCharacter phi L n lam Xi hext) =
          (CyclicLiftOppositeMatchedPairR28.lowerCharacter phi L n lam Xi hext).twist
            ((transportedLine phi L n hL hn r horder hfix hpow nu).comp
              ((QuotientGroup.mk' (normal phi)).comp (carrier phi L n).subtype))) ∧
    ∀ (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
      (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤) (hfield : chi.field ≤ lam.field),
      ∃ Z : CyclotomicMatchedPairData (normal phi) (carrier phi L n)
        (chi.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi)),
        Z.alpha = CyclicLiftOppositeMatchedPairR28.normalCharacter
          phi L n hL hn r horder hfix hpow lam ∧
        Z.alpha.field = lam.field ∧
        (∀ a, (Z.upper.character a : ℂ) = E.character a) ∧
        ∀ h, (Z.lower.character h : ℂ) = Xi.character h
end Conclusion

open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOppositionQuotientR24 CarterNegativeBaseR16
open CarterOppositionRadicalExchangeR25
open CarterGammaCoxeterSystemR18 CarterGammaWordMinimumR17 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 HeckeSameLabelSpecializationInputR28
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n =
    opposition C (standardLongest C (allBaseChoices C)) J)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l)
  (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
    (standardGeometry C (original_geometry C hstruct hroot hlevi))
    hstruct.2.2.2.2.1 (hroot hstruct))
  (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup C hstruct.2.2.2.2.1
      (hroot hstruct) (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "longest" => standardLongest C (allBaseChoices C)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "CP" => standardInducedSpace C (geo) J hJ rho
local notation "opp" => opposition C (longest) J
local notation "K0" => CarterOppositeSourceEvenPowerR27.rawCorrected
  C (longest) J hJ hminus (hBN) (root) n hn F (StandardLeviSplits.full (geo) J hJ) Xi rho hext
local notation "hnorm" => lift_normalizes_levi C (longest) J hJ hminus (hBN) (root) n hn
local notation "hpos" => StandardLeviSplits.full (geo) J hJ
local notation "hneg" => negative_split C (longest) J hJ hminus (hBN) (root) n hn (hpos)

variable (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hextreme : ∀ q ∈ T, ExtremePositiveRay
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J rho, NonnegativeCombination T q)

local notation "W" => generated (simple C (hBN) (root) (hg) (allBaseChoices C) J rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (allBaseChoices C) J rho T hT hlin
local notation "cs" => system C (hBN) (root) (hg) (allBaseChoices C)
  J hJ rho T hT hlin hextreme hgen

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V] [Nontrivial V]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

variable (hBA : BrauerRealisationInput (Ambient F.phi))
  (hBH : BrauerRealisationInput (carrier F.phi (C.levi J) (n : G)))

include hext hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hinput hwhole in
theorem exists_opposite_pair
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (S : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ)
    (hWall : CanonicalWallNormalization C (hBN) (root) (hg) (allBaseChoices C) J hJ rho
      F.phi (n : G) Xi T hT A param S alpha)
    (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    (hparam : ∀ i, param i = (Fintype.card k : ℚ) ^ a i) (sqrtq : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V × B))
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) →ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (CoxeterHeckePresentationR2.generator ℂ M
      (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i)
    (chi : OrdinaryIrreducibleCharacter G) (v : OrdinaryIrreducibleCharacter W)
    (hocc : Feit.characterInnerProduct (R).character chi.representation.character ≠ 0)
    (hScope : SourceScope (cs) a (Fintype.card k : ℝ) sqrtq)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.representation R)
      a Phi (Fintype.card k : ℝ) sqrtq
      ((CarterGammaWholeIsotypicScalarR28.postcomposition R chi.representation).comp Psi))
    (hCanonicalLongest : ∀ l : List T, (cs).IsReduced l →
      (∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)) →
      ∃ (Slong : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C (hBN) (root) (hg) (allBaseChoices C) J hJ rho
          F.phi (n : G) Xi T hT A param l Slong along) :
    ∃ (weight : W → ℕ) (c : ℤ),
      (∀ i, weight ((cs).simple i) = a i) ∧
      (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
      (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
      (c : ℂ) = WeightedInvolutionCharacterScalarR24.scalar
        (fun t => (weight t : ℤ)) v ∧
      (∀ (r : ℕ) (hr : Even r) (horder : orderOf F.phi = r)
        (hfix : F.phi (n : G) = n) (hpow : (n : G) ^ r ∈ C.levi J),
        (∃ s : ℚ, (s : ℝ) = (Fintype.card k : ℝ) ^
          (((((Finset.univ.filter (fun a : I => b.IsPos a ∧ a ∉ C.rootsIn J)).card : ℤ)
            + c : ℤ) : ℝ) / 2)) →
        ExtensionConclusion F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
          r horder hfix hpow ⟨d, rho, hirr⟩ Xi hext chi hBA hBH) ∧
      (IsSquare (Fintype.card k) →
        ∀ (r : ℕ) (hr : Even r) (horder : orderOf F.phi = r)
          (hfix : F.phi (n : G) = n) (hpow : (n : G) ^ r ∈ C.levi J),
          ExtensionConclusion F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
            r horder hfix hpow ⟨d, rho, hirr⟩ Xi hext chi hBA hBH) := by
  letI := lowerNormal F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
  obtain ⟨weight, c, hw, hconj, hz, hc, hExtension⟩ :=
    CarterOriginalOppositeConstituentR28.exists_constituent (V := V) (B := B)
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ rho hirr hcusp hminus n hn Xi hext hinput hwhole
      T hT hlin hextreme hgen A param S alpha hWall a ha hparam sqrtq
      Phi Psi hPsi chi v hocc hScope hOne hPositive hCanonicalLongest
  have hcount := CarterOppositionRootCountR28.length_eq_rootCount
    C (longest) J hJ hminus
  have hq : 0 < Fintype.card k := Fintype.card_pos
  have make (r : ℕ) (hr : Even r) (horder : orderOf F.phi = r)
      (hfix : F.phi (n : G) = n) (hpow : (n : G) ^ r ∈ C.levi J)
      (s : ℚ) (hs : (s : ℝ) = (Fintype.card k : ℝ) ^
        (((((Finset.univ.filter (fun a : I => b.IsPos a ∧ a ∉ C.rootsIn J)).card : ℤ)
          + c : ℤ) : ℝ) / 2)) :
      ExtensionConclusion F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
        r horder hfix hpow ⟨d, rho, hirr⟩ Xi hext chi hBA hBH := by
    obtain ⟨hspos, hsquare⟩ := rational_half_power (Fintype.card k) hq _ s hs
    rw [← hcount] at hsquare
    obtain ⟨E, hEirr, hEinl, hReturn⟩ :=
      hExtension s hspos hsquare r hr horder hfix hpow
    have hresponse (gamma : ℂ ≃+* ℂ)
        (A0 : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ))
        (nu : carrier F.phi (C.levi J) (n : G) ⧸
          (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
            (carrier F.phi (C.levi J) (n : G)) →* ℂˣ)
        (hXi : ∀ h x, A0 (Xi h x) = (nu (QuotientGroup.mk'
          ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
            (carrier F.phi (C.levi J) (n : G))) h) : ℂ) • Xi h (A0 x))
        (hChi : ∀ g, gamma (chi.character g) = chi.character g) :
        ∀ x, gamma (E.character x) =
          (transportedLine F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
            r horder hfix hpow nu (QuotientGroup.mk' (normal F.phi) x) : ℂ) * E.character x := by
      obtain ⟨Tchi, _, htrace⟩ := hReturn gamma nu A0 hXi hChi
      exact htrace
    refine ⟨E, hEirr, hEinl, ?_, ?_⟩
    · intro tau hLam hChi
      exact CyclicLiftOppositeMatchedPairR28.exists_galois_returns
        F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm) r horder hfix hpow
        ⟨d, rho, hirr⟩ Xi hext chi E hEirr hresponse hBA hBH tau hLam hChi
    · intro houter hcenter hproper hfield
      refine ⟨CyclicLiftOppositeMatchedPairR28.pair
        F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm) r horder hfix hpow
        ⟨d, rho, hirr⟩ Xi hext chi E hEirr hEinl hresponse hBA hBH
        houter hcenter hproper hfield, rfl, ?_, ?_, ?_⟩
      · exact CyclicLiftOppositeMatchedPairR28.pair_lower_field
          F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm) r horder hfix hpow
          ⟨d, rho, hirr⟩ Xi hext chi E hEirr hEinl hresponse hBA hBH
          houter hcenter hproper hfield
      · exact CyclicLiftOppositeMatchedPairR28.pair_upper_character
          F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm) r horder hfix hpow
          ⟨d, rho, hirr⟩ Xi hext chi E hEirr hEinl hresponse hBA hBH
          houter hcenter hproper hfield
      · exact CyclicLiftOppositeMatchedPairR28.pair_lower_character
          F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm) r horder hfix hpow
          ⟨d, rho, hirr⟩ Xi hext chi E hEirr hEinl hresponse hBA hBH
          houter hcenter hproper hfield
  refine ⟨weight, c, hw, hconj, hz, hc, ?_, ?_⟩
  · intro r hr horder hfix hpow hs
    obtain ⟨s, hs⟩ := hs
    exact make r hr horder hfix hpow s hs
  · intro hsq r hr horder hfix hpow
    obtain ⟨s, hs⟩ := square_half_power_rational (Fintype.card k) hq _ hsq
    exact make r hr horder hfix hpow s hs

end Feit.CarterOriginalOppositeMatchedPairR29
