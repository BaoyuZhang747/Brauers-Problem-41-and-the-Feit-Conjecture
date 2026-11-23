import Feit.CarterOppositeScalarExtensionR28
import Feit.OppositeIsotypicConstituentReturnR28

/-! Original opposite constituent and source response. The whole-component
scalar and extension, original commutation and constituent extraction are
reused on the SAME Xi, n, Phi/Psi and v. The source quotient line is transported
by the literal eta inverse. E is chosen before all coefficient responses.
The separate root-count dictionary and cyclotomic matched-pair tail remain
subsequent joins; no new background or raw norm input is introduced here. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalOppositeConstituentR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOppositionQuotientR24 CarterNegativeBaseR16
open CarterOppositionRadicalExchangeR25
open CarterGammaCoxeterSystemR18 CarterGammaWordMinimumR17 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 HeckeSameLabelSpecializationInputR28
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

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

set_option Elab.async false

private theorem source_response (r : ℕ) (horder : orderOf F.phi = r)
    (hfix : F.phi (n : G) = n) (hpow : (n : G) ^ r ∈ C.levi J)
    (sigma : ℂ ≃+* ℂ) :
    letI := lowerNormal F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
    ∀ (nu : carrier F.phi (C.levi J) (n : G) ⧸
      (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
        (carrier F.phi (C.levi J) (n : G)) →* ℂˣ),
    ∀ (S : (Fin d → ℂ) ≃ₛₗ[sigma.toRingHom] (Fin d → ℂ)),
      (∀ h x, S (Xi h x) = (nu (QuotientGroup.mk'
        ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (n : G))) h) : ℂ) • Xi h (S x)) →
    ∃ AC : CP ≃ₛₗ[sigma.toRingHom] CP,
      (∀ g f, AC (R g f) = R g (AC f)) ∧
      ∀ f, AC (K0 f) =
        (transportedLine F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
          r horder hfix hpow nu (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • K0 (AC f) := by
  letI := lowerNormal F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (hpos).normal
  letI : ((C.radical (negativeBase P b) J).subgroupOf
      (C.parabolic (negativeBase P b) J)).Normal := LeviSplit.normal (hneg)
  intro nu S hXi
  let AC := CarterOppositeNormalizedRangeR27.sourceReturn
    C (longest) J hJ hminus (hBN) (root) n hn F (hpos) Xi rho hext nu sigma S hXi
  refine ⟨AC, ?_, ?_⟩
  · exact CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv_right
      F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm) Xi rho hext nu sigma S hXi
      (C.parabolic b J) (C.radical b J) le_sup_left le_sup_right
      (hpos).disjoint (hpos).product
  · intro f
    exact CyclicLiftCarrierCoefficientReturnR14.corrected_return
      F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm) Xi rho hext nu sigma S hXi
      (C.parabolic b J) (C.radical b J) le_sup_left le_sup_right
      (hpos).disjoint (hpos).product
      (C.parabolic (negativeBase P b) J) (C.radical (negativeBase P b) J)
      le_sup_left le_sup_right (LeviSplit.disjoint (hneg)) (LeviSplit.product (hneg))
      (by simpa only [action_lift] using
        action_positive_parabolic_map C (longest) J hJ hminus (hBN) (root) n hn F)
      (by
        intro z hz
        rw [action_lift, ← action_positive_radical_map
          C (longest) J hJ hminus (hBN) (root) n hn F]
        exact ⟨z, hz, rfl⟩)
      (Nat.card (C.radical b J) : ℚ) r horder hfix hpow f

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

include hext hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hinput hwhole in
/-- The SAME original source produces a fixed irreducible extension with every
transported coefficient response. Scalar, stability and commutation are
derived by the original preceding results, and all responses occur after E. -/
theorem exists_constituent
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
    letI := lowerNormal F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
    ∃ (weight : W → ℕ) (c : ℤ),
      (∀ i, weight ((cs).simple i) = a i) ∧
      (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
      (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
      (c : ℂ) = WeightedInvolutionCharacterScalarR24.scalar
        (fun t => (weight t : ℤ)) v ∧
      ∀ (s : ℚ), 0 < s →
        (s : ℂ) ^ 2 = (Fintype.card k : ℂ) ^ ((C.coxeter.length opp : ℤ) + c) →
      ∀ (r : ℕ) (hr : Even r) (horder : orderOf F.phi = r)
        (hfix : F.phi (n : G) = n) (hpow : (n : G) ^ r ∈ C.levi J),
      ∃ E : Representation ℂ (Ambient F.phi) (Fin chi.dimension → ℂ),
        IsIrreducible E ∧ (∀ g, E (SemidirectProduct.inl g) = chi.representation g) ∧
        ∀ (sigma : ℂ ≃+* ℂ),
        ∀ (nu : carrier F.phi (C.levi J) (n : G) ⧸
          (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
            (carrier F.phi (C.levi J) (n : G)) →* ℂˣ),
        ∀ (S : (Fin d → ℂ) ≃ₛₗ[sigma.toRingHom] (Fin d → ℂ)),
          (∀ h x, S (Xi h x) = (nu (QuotientGroup.mk'
            ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
              (carrier F.phi (C.levi J) (n : G))) h) : ℂ) • Xi h (S x)) →
          (∀ g, sigma (chi.character g) = chi.character g) →
        ∃ Tchi : (Fin chi.dimension → ℂ) ≃ₛₗ[sigma.toRingHom] (Fin chi.dimension → ℂ),
          (∀ g x, Tchi (E g x) =
            (transportedLine F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
              r horder hfix hpow nu (QuotientGroup.mk' (normal F.phi) g) : ℂ) • E g (Tchi x)) ∧
          ∀ g, sigma (E.character g) =
            (transportedLine F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
              r horder hfix hpow nu (QuotientGroup.mk' (normal F.phi) g) : ℂ) * E.character g := by
  letI := lowerNormal F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
  letI : IsIrreducible chi.representation := chi.irreducible
  obtain ⟨weight, c, hw, hconj, hz, hc, hWhole⟩ :=
    CarterOppositeScalarExtensionR28.exists_normalized_extension (V := V) (B := B)
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ rho hirr hcusp hminus n hn Xi hext hinput hwhole
      T hT hlin hextreme hgen A param S alpha hWall a ha hparam sqrtq
      Phi Psi hPsi chi v hScope hOne hPositive hCanonicalLongest
  refine ⟨weight, c, hw, hconj, hz, hc, ?_⟩
  intro s hs hsquare r hr horder hfix hpow
  obtain ⟨Ewhole, hInl, hGen⟩ := hWhole s hs hsquare r hr horder hfix hpow
  have hcomm (a0 : IntertwiningMap R R) : Commute K0 a0.toLinearMap := by
    apply LinearMap.ext
    intro f
    exact CarterOriginalOppositeCommutantR28.full_commute
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ rho hirr hcusp (longest) hminus n hn Xi hext hinput hwhole a0 f
  obtain ⟨E, hIrr, hN, hReturn⟩ :=
    OppositeIsotypicConstituentReturnR28.exists_constituent_return
      R chi.representation K0 hcomm s F.phi Ewhole hInl hGen hocc
  refine ⟨E, hIrr, hN, ?_⟩
  intro sigma nu S0 hXi hchar
  obtain ⟨AC, hAC, hK⟩ := source_response C hstruct hroot hlevi
    F J hJ rho hminus n hn Xi hext r horder hfix hpow sigma nu S0 hXi
  exact hReturn sigma AC hAC
    (transportedLine F.phi (C.levi J) (n : G) (F.levi_map J) (hnorm)
      r horder hfix hpow nu) hK hchar

#check exists_constituent

end Feit.CarterOriginalOppositeConstituentR28
