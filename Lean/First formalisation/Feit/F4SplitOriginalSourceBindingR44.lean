import Feit.F4SplitOriginalToralPairsR34
import Feit.F4NonsplitOriginalSourceBindingR44

/-! Original split F4 order-three/four source binding. The full canonical
Jordan bijection at the standard split representative, rational-series
conjugacy and centralizer Lang identify the unchanged original character.
The same SV scalar-product formula and actual principal-series relative-Weyl
multiplicities derive its occurrence in the literal toral induction. The
retained fixed and opposite original endpoints are then applied. These are
relative-Weyl multiplicities (S3 x S3 or S4 x S2), not unipotent degrees. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4SplitOriginalSourceBindingR44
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

open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open F4NonsplitOriginalSourceBindingR44

def a2Multiplicity (i : Fin 3) : ℕ := if i = 1 then 2 else 1
def a3Multiplicity (i : Fin 5) : ℕ :=
  if i = 0 ∨ i = 4 then 1 else if i = 2 then 2 else 3

def principalMultiplicity (c : Kind) : Labels c → ℕ :=
  match c with
  | .a2a2 => fun j => a2Multiplicity j.1 * a2Multiplicity j.2
  | .a3a1 => fun j => a3Multiplicity j.1

theorem principalMultiplicity_ne_zero (c : Kind) (j : Labels c) :
    (principalMultiplicity c j : ℂ) ≠ 0 := by
  cases c
  · change (((if j.1 = 1 then 2 else 1) * (if j.2 = 1 then 2 else 1) : ℕ) : ℂ) ≠ 0
    split_ifs <;> norm_num
  · change (((if j.1 = 0 ∨ j.1 = 4 then 1 else if j.1 = 2 then 2 else 3) : ℕ) : ℂ) ≠ 0
    split_ifs <;> norm_num

/-- Actual same-series scalar products give occurrence, not merely a count. -/
theorem original_induced_occurrence {S Ddual Uchar : Type*} [Group S] [Fintype S]
    [Group Ddual] [Group Uchar] [Fintype Uchar]
    (c : Kind) (Fdual : MulAut Ddual) (s t : fixedSubgroup Fdual)
    (geometric : Ddual)
    (hgeometric : geometric * (s : Ddual) * geometric⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : Labels c ≃ series s) (unipotent : Labels c → Irr Uchar)
    (centralInduction : Uchar → ℂ) (induction : S → ℂ)
    (hscalar : ∀ j, characterInnerProduct induction ((jordan j).val : S → ℂ) =
      characterInnerProduct centralInduction (unipotent j : Uchar → ℂ))
    (hcentral : ∀ j, characterInnerProduct centralInduction (unipotent j : Uchar → ℂ) =
      (principalMultiplicity c j : ℂ))
    (chi : Irr S) (hchi : chi ∈ series t) :
    characterInnerProduct induction (chi : S → ℂ) ≠ 0 := by
  obtain ⟨v,hv⟩ := G2NonsplitOriginalSeriesBindingR43.rational_representative
    Fdual s t geometric hgeometric hLang
  have hsame : series t = series s := by rw [← hv, hseries]
  have hchi' : chi ∈ series s := hsame ▸ hchi
  let j := jordan.symm ⟨chi,hchi'⟩
  have he : (jordan j).val = chi :=
    congrArg Subtype.val (jordan.apply_symm_apply ⟨chi,hchi'⟩)
  have hv := hscalar j
  rw [he,hcentral] at hv
  rw [hv]
  exact principalMultiplicity_ne_zero c j

section Fixed
variable {G : Type*} [Group G] [Fintype G] (f : ℕ)
  {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups G} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hOrder : orderOf F.phi = f)
  (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action F.phi))
  (lam : C.levi ∅ →* ℂˣ) (c : Kind) (hlam : orderOf lam = parameterOrder c)
  (T : Finset (V ⧸ C.rootSpan ∅))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
  (hlin : LinearIndependent ℚ (fun q : T => (q : V ⧸ C.rootSpan ∅)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base ∅) 1))

local notation "S" => G
local notation "d" => parameterOrder c
local notation "rho" => linearCharacterRepresentation lam
local notation "hirr" => linearCharacterRepresentation_irreducible lam
local notation "hJ" => (Finset.empty_subset base.support)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) ∅ hJ rho
local notation "Z" => standardInflated C (geo) ∅ hJ rho
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (longest) ∅ rho T hT hlin

include hOrder hfaith hconnected hproduct htwo hunramified hequal hG1 hG2 hlam
  hAmbient hHP in
/-- The original split toral fixed branch, for the ordinary field-action range. -/
theorem exists_original_fixed_pair_from_series
    (hp : p % d = 1)
    (hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) =
        lam l ^ p)
    (hcard : Fintype.card T = 4) (hno6 : ∀ i j : T, M i j ≠ 6)
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      ∅ hJ rho T hT hlin A param)
    {W0 : Type*} [Group W0] (cs : CoxeterSystem M W0) (a : T → ℕ)
    (hscope : WeylParameterScope cs (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap R R)
    (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i)
    (chi : Irr S)
    {Ddual Uchar : Type*} [Group Ddual] [Group Uchar] [Fintype Uchar]
    (Fdual : MulAut Ddual) (s t : fixedSubgroup Fdual) (geometric : Ddual)
    (hgeometric : geometric * (s : Ddual) * geometric⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : Labels c ≃ series s) (unipotent : Labels c → Irr Uchar)
    (centralInduction : Uchar → ℂ)
    (hscalar : ∀ j, characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
        ((jordan j).val : S → ℂ) =
      characterInnerProduct centralInduction (unipotent j : Uchar → ℂ))
    (hcentral : ∀ j, characterInnerProduct centralInduction (unipotent j : Uchar → ℂ) =
      (principalMultiplicity c j : ℂ))
    (hchi : chi ∈ series t) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (CyclicLiftSourceTransportR14.action F.phi).range,
      Q.pair.alpha.field = cyclotomicField d := by
  have hocc := original_induced_occurrence c Fdual s t geometric hgeometric hLang
    series hseries jordan unipotent centralInduction
    (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
    hscalar hcentral chi hchi
  exact F4SplitOriginalToralPairsR34.exists_original_fixed_pair
    f C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
    F hOrder hfaith lam d hlam T hT hlin hAmbient hHP hp hFp hcard hno6
    A param hfamily cs a hscope hsplit fieldInput Phi hgenerator chi hocc

end Fixed

section Opposite
variable {G : Type*} [Group G] [Fintype G] (f : ℕ)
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
  (F : FieldAction C pin) (hOrder : orderOf F.phi = f)
  (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action F.phi))
  (lam : C.levi ∅ →* ℂˣ) (c : Kind) (hlam : orderOf lam = parameterOrder c)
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

local notation "S" => G
local notation "d" => parameterOrder c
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

include hOrder hfaith hconnected hproduct htwo hunramified hequal hG1 hG2 hlam hBA in
/-- The original split toral opposite branch, with the same order-three/four source. -/
theorem exists_original_opposite_pair_from_series
    (hp : p % d = d - 1)
    (hq : Fintype.card k = p ^ f) (hqmod : p ^ f % d = 1)
    (hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) = lam l ^ p)
    (hN : ∀ l : C.levi ∅, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj (n : S)) (C.levi ∅) (C.levi ∅)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm)) l) = (lam l)⁻¹)
    (hcard : Fintype.card T = 4)
    (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
      (geo) (hBN) (root))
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
    {Ddual Uchar : Type*} [Group Ddual] [Group Uchar] [Fintype Uchar]
    (Fdual : MulAut Ddual) (s t : fixedSubgroup Fdual) (geometric : Ddual)
    (hgeometric : geometric * (s : Ddual) * geometric⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : Labels c ≃ series s) (unipotent : Labels c → Irr Uchar)
    (centralInduction : Uchar → ℂ)
    (hscalar : ∀ j, characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
        ((jordan j).val : S → ℂ) =
      characterInnerProduct centralInduction (unipotent j : Uchar → ℂ))
    (hcentral : ∀ j, characterInnerProduct centralInduction (unipotent j : Uchar → ℂ) =
      (principalMultiplicity c j : ℂ))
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
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (CyclicLiftSourceTransportR14.action F.phi).range,
      Q.pair.alpha.field = cyclotomicField d := by
  have hocc := original_induced_occurrence c Fdual s t geometric hgeometric hLang
    series hseries jordan unipotent centralInduction
    (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
    hscalar hcentral chi hchi
  exact F4SplitOriginalToralPairsR34.exists_original_opposite_pair
    f C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
    F hOrder hfaith lam d hlam hminus T hT hlin hextreme hgen hBA
    (parameterOrder_cases c) hp hq hqmod hFp hN hcard hinput hBH A param hfamily
    a ha hparam hscope hsplit fieldInput sqrtq Phi Psi hPsi chi v hocc
    hScope hOne hPositive hWall hLongest

end Opposite

end Feit.F4SplitOriginalSourceBindingR44
