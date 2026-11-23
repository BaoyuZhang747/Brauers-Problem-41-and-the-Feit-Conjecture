import Feit.G2SplitOriginalAllResiduesR43
import Feit.G2NonsplitOriginalSeriesBindingR43

/-!
Original split order-three G2 series binding. The selected character is in
the original series at t. Connected-centralizer Lang descends geometric
conjugacy to the chosen split parameter s. The same rational Lusztig series
and canonical Jordan bijection identify its label. The published scalar-
product identity (SV Eq. 4.1, split w1=1) and the split A2 principal-series
multiplicities 1,2,1 derive its occurrence in the literal toral induction.
Only then are the retained fixed/opposite native constructions invoked.

The precise canonical scalar-product and centralizer principal-series table
are established source inputs. The same toral line, root/Hecke dictionary,
positive specialization and normalization of the R43 endpoint are retained.
No chosen-character occurrence or matched relation is an input.
-/
noncomputable section
set_option Elab.async false
namespace Feit.G2SplitOriginalSeriesBindingR44
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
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


/-- The canonical scalar-product source is evaluated only after the
original character has been transported into the chosen split series. -/
theorem original_induced_occurrence {Ddual K : Type*} [Group Ddual]
    [Group K] [Fintype K] (Fdual : MulAut Ddual)
    (s t : fixedSubgroup Fdual) (geometric : Ddual)
    (hgeometric : geometric * (s : Ddual) * geometric⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : Fin 3 ≃ series s) (unipotent : Fin 3 → Irr K)
    (centralInduction : K → ℂ) (induction : S → ℂ)
    (hscalar : ∀ j, characterInnerProduct induction ((jordan j).val : S → ℂ) =
      characterInnerProduct centralInduction (unipotent j : K → ℂ))
    (hcentral : ∀ j : Fin 3,
      characterInnerProduct centralInduction (unipotent j : K → ℂ) =
        if j = 1 then (2 : ℂ) else 1)
    (chi : Irr S) (hchi : chi ∈ series t) :
    characterInnerProduct induction (chi : S → ℂ) ≠ 0 := by
  obtain ⟨v, hv⟩ := G2NonsplitOriginalSeriesBindingR43.rational_representative
    Fdual s t geometric hgeometric hLang
  have hsame : series t = series s := by rw [← hv, hseries]
  have hchi' : chi ∈ series s := hsame ▸ hchi
  let j := jordan.symm ⟨chi, hchi'⟩
  have he : (jordan j).val = chi :=
    congrArg Subtype.val (jordan.apply_symm_apply ⟨chi, hchi'⟩)
  have hvalue := hscalar j
  rw [he, hcentral] at hvalue
  rw [hvalue]
  split <;> norm_num


include Aut hF hconnected hproduct htwo hunramified hequal hG1 hG2 hlam hBA in
theorem exists_original_split_pair_from_series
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
    {Ddual K : Type*} [Group Ddual] [Group K] [Fintype K]
    (Fdual : MulAut Ddual) (s t : fixedSubgroup Fdual) (geometric : Ddual)
    (hgeometric : geometric * (s : Ddual) * geometric⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : Fin 3 ≃ series s) (unipotent : Fin 3 → Irr K)
    (centralInduction : K → ℂ)
    (hscalar : ∀ j, characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
        ((jordan j).val : S → ℂ) =
      characterInnerProduct centralInduction (unipotent j : K → ℂ))
    (hcentral : ∀ j : Fin 3,
      characterInnerProduct centralInduction (unipotent j : K → ℂ) =
        if j = 1 then (2 : ℂ) else 1)
    (hchi : chi ∈ series t)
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
  have hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
        (chi : S → ℂ) ≠ 0 :=
    original_induced_occurrence sigma f Fdual s t geometric hgeometric hLang
      series hseries jordan unipotent centralInduction _ hscalar hcentral chi hchi
  exact G2SplitOriginalAllResiduesR43.exists_original_split_pair
    (sigma := sigma) (f := f) (hf := hf) (Aut := Aut) (C := C)
    (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hF := hF) (lam := lam) (hlam := hlam) (hminus := hminus)
    (T := T) (hT := hT) (hlin := hlin) (hextreme := hextreme) (hgen := hgen)
    (hBA := hBA) hq hqmod hFp hN hcard ha2 hinput hHP hBH A param
    hfamily a ha hparam hscope hsplit fieldInput sqrtq Phi Psi hPsi chi v hocc
    hScope hOne hPositive hWall hLongest

end Feit.G2SplitOriginalSeriesBindingR44
