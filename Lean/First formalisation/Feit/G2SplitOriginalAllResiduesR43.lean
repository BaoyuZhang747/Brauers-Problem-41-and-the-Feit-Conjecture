import Feit.G2SplitOriginalFixedPairR31
import Feit.G2SplitOriginalOppositePairR31

/-!
The complete original split order-three G2 series, with q=1 modulo3.
The defining prime's two possible nonzero residues are derived from q=p^f
and f>0. Both native branches retain the SAME original induced constituent,
torus line and relative A2 data, and the exact lower field Q(zeta3).
The fixed branch reuses the same positive specialization Psi: equality of
its parameters transports the native field theorem instead of assuming a
second unrelated Hecke model. The opposite branch's canonical normalization
inputs retain their existing precise published/source interpretation.
This completes the split subcase of exc:g2-isolated, not all isolated series.
-/
noncomputable section
set_option Elab.async false
namespace Feit.G2SplitOriginalAllResiduesR43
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

variable {X0 : Type*} [Group X0] (sigma : X0 →* X0) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma f)]
  (Aut : G2OriginalIsolatedOddR29.FieldRecognition (automorphism sigma f hf) f)
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups (fixed sigma f)} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = automorphism sigma f hf)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 3)
  (hminus : ∀ i : I, P.root (C.act C.longest i) = -P.root i)
  (T : Finset (X ⧸ C.rootSpan ∅))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C
    (original_geometry C hstruct hroot hlevi) (allBaseChoices C) ∅
      (linearCharacterRepresentation lam)) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam), NonnegativeCombination T q)
  (hBA : BrauerRealisationInput (Ambient F.phi))
  {V0 : Type*} [AddCommGroup V0] [Module (RatFunc ℂ) V0]
  [FiniteDimensional (RatFunc ℂ) V0] [Nontrivial V0]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

local notation "S" => fixed sigma f
local notation "rho" => linearCharacterRepresentation lam
local notation "hirr" => linearCharacterRepresentation_irreducible lam
local notation "hJ" => (Finset.empty_subset base.support)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "choices" => allBaseChoices C
local notation "longest" => standardLongest C (choices)
local notation "n" => C.lift (opposition C (longest) ∅)
local notation "hn" => C.lift_quotient (opposition C (longest) ∅)
local notation "hnorm" => lift_normalizes_levi C (longest) ∅ hJ hminus (hBN) (root) n hn
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) ∅ hJ rho
local notation "Z" => standardInflated C (geo) ∅ hJ rho
local notation "W0" => generated (simple C (hBN) (root) (hg) (choices) ∅ rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (choices) ∅ rho T hT hlin
local notation "cs" => system C (hBN) (root) (hg) (choices) ∅ hJ rho T hT hlin hextreme hgen


include Aut hF hconnected hproduct htwo hunramified hequal hG1 hG2 hlam hBA in
theorem exists_original_split_pair
    (hq : Fintype.card k = p ^ f) (hqmod : p ^ f % 3 = 1)
    (hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) = lam l ^ p)
    (hN : ∀ l : C.levi ∅, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj (n : S)) (C.levi ∅) (C.levi ∅)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm)) l) = (lam l)⁻¹)
    (hcard : Fintype.card T = 2) (ha2 : ∀ i j : T, i ≠ j → M i j = 3)
    (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
      (geo) (hBN) (root))
    (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base ∅) 1))
    (hBH : BrauerRealisationInput (carrier F.phi (C.levi ∅) (n : S)))
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (choices)
      ∅ hJ rho T hT hlin A param)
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
    (chi : Irr S) (v : OrdinaryIrreducibleCharacter W0)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
        (chi : S → ℂ) ≠ 0)
    (hScope : SourceScope (cs) a (Fintype.card k : ℝ) sqrtq)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.realization.representation R)
      a Phi (Fintype.card k : ℝ) sqrtq
      ((CarterGammaWholeIsotypicScalarR28.postcomposition R chi.realization.representation).comp
        Psi.toAlgHom))
    (hWall : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) (n : S)) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) (n : S) l) = rho l) →
      ∃ (S0 : T → (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (alpha : T → ℝ),
        CanonicalWallNormalization C (hBN) (root) (hg) (choices) ∅ hJ rho
          F.phi (n : S) Xi T hT A param S0 alpha)
    (hLongest : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) (n : S)) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) (n : S) l) = rho l) →
      ∀ l : List T, (cs).IsReduced l →
      (∀ w : W0, (cs).length w ≤ (cs).length ((cs).wordProd l)) →
      ∃ (Slong : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C (hBN) (root) (hg) (choices) ∅ hJ rho
          F.phi (n : S) Xi T hT A param l Slong along) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = cyclotomicField 3 := by
  classical
  have hresidue : p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt := Nat.mod_lt p (by decide : 0 < 3)
    have hNonzeroResidue : p % 3 ≠ 0 := by
      intro hz
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
      rw [hj, pow_succ, Nat.mul_mod, hz, mul_zero, Nat.zero_mod] at hqmod
      norm_num at hqmod
    omega
  rcases hresidue with hp | hp
  · have hparams : (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) =
        (fun i : T => ((Fintype.card k : ℝ) : ℂ) ^ a i) := by
      funext i
      change (param i : ℂ) = ((Fintype.card k : ℝ) : ℂ) ^ a i
      rw [hparam]
      norm_cast
    have hfixed := G2SplitOriginalFixedPairR31.exists_original_fixed_pair
      (sigma := sigma) (f := f) (hf := hf) (Aut := Aut) (C := C)
      (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
      (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
      (F := F) (hF := hF) (lam := lam) (hlam := hlam) (T := T) (hT := hT)
      (hlin := hlin) (hAmbient := hBA) (hHP := hHP) (hp := hp) (_hq := hq)
      (hFp := hFp) (hcard := hcard) (ha2 := ha2) (A := A) (param := param)
      (hfamily := hfamily) («cs» := cs) (a := a) (hscope := hscope)
      (hsplit := hsplit) (fieldInput := fieldInput)
    rw [hparams] at hfixed
    exact hfixed Psi hPsi chi hocc
  · exact G2SplitOriginalOppositePairR31.exists_original_opposite_pair
      (sigma := sigma) (f := f) (hf := hf) (Aut := Aut) (C := C)
      (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
      (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
      (F := F) (hF := hF) (lam := lam) (hlam := hlam) (hminus := hminus)
      (T := T) (hT := hT) (hlin := hlin) (hextreme := hextreme) (hgen := hgen)
      (hBA := hBA) (hp := hp) (hq := hq) (hqmod := hqmod) (hFp := hFp)
      (hN := hN) (hcard := hcard) (ha2 := ha2) (hinput := hinput) (hBH := hBH)
      (A := A) (param := param) (hfamily := hfamily) (a := a) (ha := ha)
      (hparam := hparam) (hscope := hscope) (hsplit := hsplit)
      (fieldInput := fieldInput) (sqrtq := sqrtq) (Phi := Phi) (Psi := Psi)
      (hPsi := hPsi) (chi := chi) (v := v) (hocc := hocc) (hScope := hScope)
      (hOne := hOne) (hPositive := hPositive) (hWall := hWall) (hLongest := hLongest)

end Feit.G2SplitOriginalAllResiduesR43
