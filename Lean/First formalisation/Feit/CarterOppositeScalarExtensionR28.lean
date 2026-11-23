import Feit.CarterOppositeWholeScalarR28
import Feit.CarterOriginalOppositeCommutantR28
import Feit.CarterOppositeNormalizedRangeR27

/-! The original opposite scalar supplies the norm needed by the existing
range extension. Full commutation supplies stability. The normalization is a
positive rational s with s^2=q^(n_U+c_v), the algebraic formulation of the
manuscript's rationality condition; q need not be a square. This is only the
whole-isotypic extension join. Primitive extraction and coefficient/matched
pair conclusions remain subsequent attachments. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositeScalarExtensionR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOppositionQuotientR24 CarterNegativeBaseR16
open CarterGammaCoxeterSystemR18 CarterGammaWordMinimumR17 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 HeckeSameLabelSpecializationInputR28
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open RadicalSemilinearReturnR13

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
local notation "AB" => CarterOppositeRawNormAttachmentR28.rawAB
  C (longest) J hJ hminus (hBN) (root) n hn (geo) rho

set_option Elab.async false

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hinput hwhole in
/-- This consumes the already proved original AB equality as an ordinary
intermediate result. It derives the range norm and stability, then uses the
same original normalized extension constructor. -/
theorem extension_of_scalar
    (e : IntertwiningMap R R) (c : ℤ)
    (hScalar : ∀ x ∈ LinearMap.range e.toLinearMap,
      AB x = (Fintype.card k : ℂ) ^ ((C.coxeter.length opp : ℤ) + c) • x)
    (s : ℚ) (hs : 0 < s)
    (hsquare : (s : ℂ) ^ 2 = (Fintype.card k : ℂ) ^ ((C.coxeter.length opp : ℤ) + c))
    (r : ℕ) (hr : Even r) (horder : orderOf F.phi = r)
    (hfix : F.phi (n : G) = n) (hpow : (n : G) ^ r ∈ C.levi J) :
    ∃ E : Representation ℂ (Ambient F.phi) (LinearMap.range e.toLinearMap),
      (∀ g, E (SemidirectProduct.inl g) = e.range.toRepresentation g) ∧
      ∀ x : LinearMap.range e.toLinearMap,
        (E (generatorElement F.phi) x).val = (s : ℂ)⁻¹ • K0 x.val := by
  have hstable : ∀ x : CP, x ∈ LinearMap.range e.toLinearMap →
      K0 x ∈ LinearMap.range e.toLinearMap :=
    CarterOriginalOppositeCommutantR28.range_stable C hstruct hroot hlevi
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp
      (longest) hminus n hn Xi hext hinput hwhole e
  have hnorm (x : LinearMap.range e.toLinearMap) :
      (radical (K := ℂ) (V := Fin d → ℂ) (C.radical b J) *
        radical (K := ℂ) (V := Fin d → ℂ) (C.radical (negativeBase P b) J)) x.val.val =
          (s : ℂ) ^ 2 • x.val.val := by
    have hx := congrArg (fun f : CP => f.val) (hScalar x.val x.property)
    rw [CarterOppositeRawNormAttachmentR28.rawAB_value, ← hsquare] at hx
    exact hx
  let E := CarterOppositeNormalizedRangeR27.extension C (longest) J hJ hminus
    (hBN) (root) n hn F ((geo).full J hJ) Xi rho hext e hstable s
    r hr horder hfix hpow (ne_of_gt hs) hnorm
  refine ⟨E, ?_, ?_⟩
  · exact CarterOppositeNormalizedRangeR27.extension_inl C (longest) J hJ hminus
      (hBN) (root) n hn F ((geo).full J hJ) Xi rho hext e hstable s
      r hr horder hfix hpow (ne_of_gt hs) hnorm
  · exact CarterOppositeNormalizedRangeR27.extension_generator_value C (longest) J hJ hminus
      (hBN) (root) n hn F ((geo).full J hJ) Xi rho hext e hstable s
      r hr horder hfix hpow (ne_of_gt hs) hnorm

#check extension_of_scalar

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
/-- The scalar and normalized whole-isotypic extension share the SAME original
source, word family and character label. The scalar is derived here; only the
manuscript's positive rational normalization condition remains conditional. -/
theorem exists_normalized_extension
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
      ∀ (s : ℚ), 0 < s →
        (s : ℂ) ^ 2 = (Fintype.card k : ℂ) ^ ((C.coxeter.length opp : ℤ) + c) →
      ∀ (r : ℕ), Even r → orderOf F.phi = r →
        F.phi (n : G) = n → (n : G) ^ r ∈ C.levi J →
      ∃ E : Representation ℂ (Ambient F.phi)
          (LinearMap.range (IsotypicCharacterProjectorR2.operator chi.representation R)),
        (∀ g, E (SemidirectProduct.inl g) =
          (IsotypicCharacterProjectorR2.intertwiner chi.representation R).range.toRepresentation g) ∧
        ∀ x : LinearMap.range (IsotypicCharacterProjectorR2.operator chi.representation R),
          (E (generatorElement F.phi) x).val = (s : ℂ)⁻¹ • K0 x.val := by
  obtain ⟨ht, hu, he⟩ := original_fixed_facts C hstruct htwo hunramified hequal (hg)
  obtain ⟨weight, c, m, hw, hconj, hz, hc, hm, hcard, hscalar⟩ :=
    CarterOppositeWholeScalarR28.exists_whole_scalar (V := V) (B := B)
      C (hBN) (root) (hg) (allBaseChoices C) J hJ rho T hT hlin hextreme hgen
      F.phi n Xi hext pin (hproduct hstruct) hstruct.2.2.2.2.2.2
      (hG1 hstruct) (hG2 hstruct) ht hu he hirr hcusp hminus hn A param S alpha hWall
      a ha hparam sqrtq Phi Psi hPsi chi v hScope hOne hPositive hCanonicalLongest
  rw [Subsingleton.elim (Fintype.ofFinite W) (inferInstance : Fintype W)] at hc
  refine ⟨weight, c, hw, hconj, hz, hc, ?_⟩
  intro s hs hsquare r hr horder hfix hpow
  exact extension_of_scalar C hstruct hroot hlevi hproduct htwo hunramified hequal
    hG1 hG2 F J hJ rho hirr hcusp hminus n hn Xi hext hinput hwhole
    (IsotypicCharacterProjectorR2.intertwiner chi.representation R) c hscalar
    s hs hsquare r hr horder hfix hpow

#check exists_normalized_extension

end Feit.CarterOppositeScalarExtensionR28
