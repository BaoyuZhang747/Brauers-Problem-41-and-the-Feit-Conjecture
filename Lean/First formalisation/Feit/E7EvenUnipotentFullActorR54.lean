import Feit.E7UnipotentOriginalR36
import Feit.CyclotomicMatchedRealization

/-! Same characteristic-two unipotent pair and its full original actor.
The two original callers construct the upper and C24 lower internally using
the retained uniform HC inputs. The exact field-recognition action then
identifies the full stabilizer; all matrices, the literal intersection and
the faithful lower character are preserved. Actual E7 geometry, HC branch
population, cover identification and all-character exhaustion remain internal.
No matched pair or original Conclusion is a public raw input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7EvenUnipotentFullActorR54
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 OrdinaryFieldOriginalConclusionR33
open scoped MatrixGroups

private theorem attach_original {X : Type} [Group X]
    (sigma : X →* X) (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma f)]
    (A : G2OriginalIsolatedOddR29.FieldRecognition (automorphism sigma f hf) f)
    (chi : Irr (fixed sigma f))
    (hinv : ∀ g, chi (automorphism sigma f hf g) = chi g)
    (h : E7OriginalCyclicLowerR36.Conclusion sigma f hf chi) :
    ∃ Q : CyclotomicMatchedPairRealization (fixed sigma f)
        chi.realization chi.realization.automorphismStabilizer,
      Nat.card (Q.normal ⊓ Q.lower : Subgroup Q.ambient) = 24 ∧
      IsCyclic (Q.normal ⊓ Q.lower : Subgroup Q.ambient) ∧
      Q.pair.alpha.degree = 1 ∧ Function.Injective Q.pair.alpha.character ∧
      Q.pair.alpha.field = cyclotomicField 24 := by
  obtain ⟨H, P, hcard, hcyclic, hdegree, hinjective, hfield⟩ := h
  have hst : characterStabilizer chi = chi.realization.automorphismStabilizer := by
    ext a
    change (∀ g, chi (a g) = chi g) ↔
      (∀ g, chi.realization.character (a g) = chi.realization.character g)
    rw [chi.realization_character]
  have haction : (conjugationImage (normal (automorphism sigma f hf))).map
      (MulAut.congr (normalEquiv (automorphism sigma f hf)).symm).toMonoidHom =
        chi.realization.automorphismStabilizer :=
    (G2OriginalIsolatedOddR29.action_image (automorphism sigma f hf) f A).trans
      ((G2OriginalIsolatedOddR29.stabilizer_eq_top
        (automorphism sigma f hf) f A chi hinv).symm.trans hst)
  let Q := P.realizationOfUpperTrace chi.realization chi.realization.automorphismStabilizer
    (normalEquiv (automorphism sigma f hf)).symm (fun n => P.upper_affords n) haction
  exact ⟨Q, hcard, hcyclic, hdegree, hinjective, hfield⟩

open CategoryTheory AlgebraicGeometry Representation NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open CarterOriginalBaseFactProposalsR14 CarterConstructedOriginalDataR16
open CarterConstructedLongestFactsR15 CarterOffGammaRawReverseR15
open CarterOriginalCharacterExtensionR25 OrdinaryFieldLocalGlobalUpperR32
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
set_option Elab.async false

section Original
variable (F0 L : Type) [Field F0] [Fintype F0] [Field L]
  [Algebra F0 L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F0 L G sigma)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]

local notation "S" => fixed (pointEnd L sigma) f
local notation "phi" => automorphism (pointEnd L sigma) f hf

variable (A : G2OriginalIsolatedOddR29.FieldRecognition ((automorphism (pointEnd L sigma) f hf)) f)
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups (fixed (pointEnd L sigma) f)} (C : RootCoordinates P b B)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2) (hlevi : StandardLeviSignature C 2)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2) (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2) (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2) (hG2 : AdditiveGeometrySignature C 2)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hphi : F.phi = (automorphism (pointEnd L sigma) f hf))
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)

local notation "FA" => literalFieldAction C F (phi) hphi

variable
  (hAmbient : BrauerRealisationInput (Ambient ((automorphism (pointEnd L sigma) f hf))))
  (hHP : BrauerRealisationInput (carrier ((automorphism (pointEnd L sigma) f hf)) (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1))
  (chi : Irr (fixed (pointEnd L sigma) f))
  (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
      J hJ rho)).character (chi : (fixed (pointEnd L sigma) f) → ℂ) ≠ 0)
variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hKeq : K = cyclotomicField 24)
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
variable (alphaUnit : cyclotomicClosureˣ)
  (hinv : ∀ g, chi (((automorphism (pointEnd L sigma) f hf)) g) = chi g)
  (models : Models ((automorphism (pointEnd L sigma) f hf)) K hK hI alphaUnit)
variable (hBH : ∀ H : Subgroup (Ambient ((automorphism (pointEnd L sigma) f hf))), BrauerRealisationInput H)
variable (embedding : SL(2, ZMod 2) × SL(6, ZMod 2) →* fixed (pointEnd L sigma) 1)
  (hembedding : Function.Injective embedding)
variable (UG : Set (Irr (fixed (pointEnd L sigma) f))) (omegaG : UG → ℂ)

variable
  (hNL : BrauerRealisationInput
    (Subgroup.subgroupOf (lower ((automorphism (pointEnd L sigma) f hf)) (C.levi J)) (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1)))
  (hQL : letI := lowerNormal ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1 (((literalFieldAction C F (automorphism (pointEnd L sigma) f hf) hphi)).levi_map J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1 ⧸
      Subgroup.subgroupOf (lower ((automorphism (pointEnd L sigma) f hf)) (C.levi J)) (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1)))
  {H0 : Type*} [Group H0] [Finite H0] (pi : C.levi J →* H0) (psi : MulAut H0)
  (thetaH : Irr H0)
  (hquot : OriginalAdjointQuotientInputR29.Input ((automorphism (pointEnd L sigma) f hf)) (C.levi J) (((literalFieldAction C F (automorphism (pointEnd L sigma) f hf) hphi)).levi_map J)
    pi psi (sourceCharacter C J rho hirr) thetaH)
  (bLambda : (sourceCharacter C J rho hirr).fieldˣ)
  (q0 : Kˣ) (hq : (q0 : K) = (2 : K) ^ f) (a : ℤ)
  (xi : ℂ) (i : Fin 6) (hxi : xi = E7CyclicTwentyFourLineR36.phase i)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) =
    xi * (((2 : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ) ^ f)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
    UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda
local notation "Coeff" => coefficientField (phi) K hK hI alphaUnit
local notation "Base" => baseField (phi) K hK hI alphaUnit
local notation "iK" => OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
  (phi) K hK hI alphaUnit

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

variable (hcompletion : ∀ alpha : cyclotomicClosureˣ,
  FinitePlaceGalois.CompletionInput (baseField ((automorphism (pointEnd L sigma) f hf)) K hK hI alpha)
    (coefficientField ((automorphism (pointEnd L sigma) f hf)) K hK hI alpha))
local notation "uniformModels" => fun alpha => originalModels (phi) K hK hI alpha
  (hcompletion alpha)

include F hphi hAmbient hcompletion A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hocc hlambdaK hchiK hKeq hinv hBH hembedding in
/- In the toral branch the normalization root is chosen natively as one. -/
theorem toral_original_full_stabilizer
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ Q : CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) f)
        chi.realization chi.realization.automorphismStabilizer,
      Nat.card (Q.normal ⊓ Q.lower : Subgroup Q.ambient) = 24 ∧
      IsCyclic (Q.normal ⊓ Q.lower : Subgroup Q.ambient) ∧
      Q.pair.alpha.degree = 1 ∧ Function.Injective Q.pair.alpha.character ∧
      Q.pair.alpha.field = cyclotomicField 24 := by
  apply attach_original (pointEnd L sigma) f hf A chi hinv
  exact E7UnipotentOriginalR36.toral_original_from_uniform
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain)
    (f := f) (hf := hf) (A := A) (C := C) (hstruct := hstruct) (hroot := hroot)
    (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (hG1 := hG1) (hG2 := hG2) (F := F) (hphi := hphi) (J := J) (hJ := hJ)
    (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
    (chi := chi) (hocc := hocc) (K := K) (hKeq := hKeq) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (hK := hK) (hI := hI) (hinv := hinv) (hBH := hBH) (embedding := embedding) (hembedding := hembedding)
    (UG := UG) (omegaG := omegaG) (hcompletion := hcompletion)
    hlambda hFrobOne

include hAmbient hcompletion A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hNL hQL hocc hlambdaK hchiK hKeq hinv hBH hembedding
  hq hxi hfull hFrob in
/- Original cohomological data vary only by coefficient extension. Choose
one alpha after the fixed original xi, then derive both upper and lower data. -/
theorem nontoral_original_full_stabilizer
    (uniformD : ∀ (alpha : cyclotomicClosureˣ) (v : Places (phi) K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data
        (v.adicCompletion (baseField (phi) K hK hI alpha)) H0 psi f
        (Units.map (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
          (phi) K hK hI alpha v).toMonoidHom (bK))
        (Units.map (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
          (phi) K hK hI alpha v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues (phi) (C.levi J) ((FA).levi_map J)
          pi psi (sourceCharacter C J rho hirr) thetaH hquot K hlambdaK
          (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding (phi) K hK hI alpha v)))
    (uniformCompare : ∀ (alpha : cyclotomicClosureˣ) (v : Places (phi) K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (uniformModels alpha v).closure),
      (∀ x : coefficientField (phi) K hK hI alpha, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI alpha).toAmbient.field_le_closure x) =
          (uniformModels alpha v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier (phi) (C.levi J) 1)
        (uniformModels alpha v).closure j) :
    ∃ Q : CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) f)
        chi.realization chi.realization.automorphismStabilizer,
      Nat.card (Q.normal ⊓ Q.lower : Subgroup Q.ambient) = 24 ∧
      IsCyclic (Q.normal ⊓ Q.lower : Subgroup Q.ambient) ∧
      Q.pair.alpha.degree = 1 ∧ Function.Injective Q.pair.alpha.character ∧
      Q.pair.alpha.field = cyclotomicField 24 := by
  apply attach_original (pointEnd L sigma) f hf A chi hinv
  exact E7UnipotentOriginalR36.nontoral_original_from_uniform
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain)
    (f := f) (hf := hf) (A := A) (C := C) (hstruct := hstruct) (hroot := hroot)
    (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (hG1 := hG1) (hG2 := hG2) (F := F) (hphi := hphi) (J := J) (hJ := hJ)
    (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
    (chi := chi) (hocc := hocc) (K := K) (hKeq := hKeq) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (hK := hK) (hI := hI) (hinv := hinv) (hBH := hBH) (embedding := embedding) (hembedding := hembedding)
    (UG := UG) (omegaG := omegaG) (hcompletion := hcompletion) (hNL := hNL) (hQL := hQL) (pi := pi)
    (psi := psi) (thetaH := thetaH) (hquot := hquot) (bLambda := bLambda) (q0 := q0) (hq := hq)
    (a := a) (xi := xi) (i := i) (hxi := hxi) (hfull := hfull) (hFrob := hFrob)
    uniformD uniformCompare

end Original
end Feit.E7EvenUnipotentFullActorR54
