import Feit.CarterOppositeRawNormAttachmentR28
import Feit.CarterGammaWholeIsotypicScalarR28
import Feit.CarterGammaOriginalFieldEvaluatorR28
import Feit.CarterGammaLongestReflectionEnumerationR24

/-! The original opposite-pair AB scalar on the whole prescribed isotypic
component. The raw norm is proved from the same original operators. Established
canonical HC normalization and SAME-label specialization inputs remain explicit.
The final exponent is integral; no truncated subtraction is used. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOppositeWholeScalarR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 CyclicLiftQuotientR14
open CyclicLiftSourceTransportR14 CoxeterHeckePresentationR2
open CarterOppositionQuotientR24 HeckeSameLabelSpecializationInputR28

private theorem product_parameters {B : Type*} (q : ℂ) (a : B → ℕ)
    (param : B → ℚ) (hp : ∀ i, (param i : ℂ) = q ^ a i) (l : List B) :
    (((l.map (fun i => (param i : ℝ))).prod : ℝ) : ℂ) =
      q ^ (l.map a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Complex.ofReal_mul,
      Complex.ofReal_ratCast, hp, ih, pow_add]

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q)
  (phi : MulAut G) (n0 : D.N)
  (Xi : Representation ℂ (carrier phi (C.levi J) (n0 : G)) (Fin d → ℂ))
  (hext : ∀ a : C.levi J, Xi (lowerHom phi (C.levi J) (n0 : G) a) = rho a)

local instance carrierFintype : Fintype (carrier phi (C.levi J) (n0 : G)) := Fintype.ofFinite _
local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen
local notation "geom" => standardGeometry C hgeo
local notation "opp" => opposition C (standardLongest C longest) J
local notation "R" => CarterOriginalCommutantInterfaceR25.action C geom J hJ rho
local notation "CP" => standardInducedSpace C geom J hJ rho

variable {F : Type*} [Field F] [Fintype F]
  (pin : SplitFieldPinning C F) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hG1 : FullToReducedGeometry C)
  (hG2 : AdditiveRootProduct C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  (hn0 : QuotientGroup.mk' (D.B.subgroupOf D.N) n0 = opposition C (standardLongest C longest) J)
  (A : T → IntertwiningMap
    (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho)
    (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho))
  (param : T → ℚ)
  (S : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ)
  (hWall : CanonicalWallNormalization C hBN hroot hgeo longest J hJ rho
    phi (n0 : G) Xi T hT A param S alpha)

local notation "AB" => CarterOppositeRawNormAttachmentR28.rawAB C (standardLongest C longest)
  J hJ hminus hBN hroot n0 hn0 geom rho

set_option Elab.async false

include hext pin hproduct hcomm hG1 hG2 htwo hunramified hequal hirr hcusp hWall in
/-- The actual original AB norm, with no supplied pairing or operator norm. -/
theorem rawAB_norm (q : T → ℂ) (hodd : ∀ i j, ¬Even (M i j) → q i = q j)
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M q →ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (generator ℂ M q i) = A i)
    (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l))
    (Slong : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (along : ℂ)
    (hLong : CanonicalLongestNormalization C hBN hroot hgeo longest J hJ rho
      phi (n0 : G) Xi T hT A param l Slong along) :
    (((l.map (fun i => (param i : ℝ))).prod : ℝ) : ℂ) • AB =
      ((Fintype.card F ^ C.coxeter.length opp : ℕ) : ℂ) •
        (word (fun i => (A i).toLinearMap) l) ^ 2 := by
  apply CarterOppositeRawNormAttachmentR28.operator_eq_of_raw_pairing
    C (standardLongest C longest) J hJ hminus hBN hroot n0 hn0 geom rho phi Xi hproduct
  intro f g
  exact CarterOppositionCanonicalRawPairingR28.opposition_raw_pairing
    C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen phi n0 Xi hext
    pin hproduct hcomm hG1 hG2 htwo hunramified hequal hirr hcusp hminus hn0
    A param S alpha hWall q hodd Psi hPsi l hl hmax Slong along hLong f g

#check rawAB_norm

private theorem reflection_weight_sum (a : T → ℕ) (weight : W → ℕ)
    (hw : ∀ i, weight ((cs).simple i) = a i)
    (hconj : ∀ w t, weight (w * t * w⁻¹) = weight t)
    (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)) :
    letI : Fintype W := Fintype.ofFinite _
    (∑ t ∈ Finset.univ.filter (cs).IsReflection, weight t) = (l.map a).sum := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  have hset : Finset.univ.filter (cs).IsReflection = ((cs).rightInvSeq l).toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (CarterGammaLongestReflectionEnumerationR24.mem_rightInvSeq_iff_of_maximal
      C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen l hmax t).symm
  rw [hset, List.sum_toFinset _ hl.nodup_rightInvSeq]
  simpa only [hw] using
    CarterGammaLongestReflectionEnumerationR24.sum_rightInvSeq (cs) weight hconj l

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V] [Nontrivial V]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

include hext pin hproduct hcomm hG1 hG2 htwo hunramified hequal hirr hcusp hWall in
/-- Proposition4.15's original AB scalar on the entire prescribed chi-projector.
All canonical HC and SAME-label inputs remain explicit. Uniform longest
normalization is source data, not an assumed raw norm. -/
theorem exists_whole_scalar (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    (hparam : ∀ i, param i = (Fintype.card F : ℚ) ^ a i) (r : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V × B))
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i => ((Fintype.card F : ℝ) : ℂ) ^ a i) →ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (generator ℂ M (fun j => ((Fintype.card F : ℝ) : ℂ) ^ a j) i) = A i)
    (chi : OrdinaryIrreducibleCharacter G) (v : OrdinaryIrreducibleCharacter W)
    (hScope : SourceScope (cs) a (Fintype.card F : ℝ) r)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.representation R)
      a Phi (Fintype.card F : ℝ) r
      ((CarterGammaWholeIsotypicScalarR28.postcomposition R chi.representation).comp Psi))
    (hCanonicalLongest : ∀ l : List T, (cs).IsReduced l →
      (∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)) →
      ∃ (Slong : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C hBN hroot hgeo longest J hJ rho
          phi (n0 : G) Xi T hT A param l Slong along) :
    letI : Fintype W := Fintype.ofFinite _
    ∃ (weight : W → ℕ) (c : ℤ) (m : ℕ),
      (∀ i, weight ((cs).simple i) = a i) ∧
      (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
      (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
      (c : ℂ) = WeightedInvolutionCharacterScalarR24.scalar
        (fun t => (weight t : ℤ)) v ∧
      (m : ℤ) = (∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c ∧
      Nat.card (C.radical b J) = Fintype.card F ^ C.coxeter.length opp ∧
      ∀ x ∈ LinearMap.range (IsotypicCharacterProjectorR2.operator chi.representation R),
        AB x = (Fintype.card F : ℂ) ^ ((C.coxeter.length opp : ℤ) + c) • x := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, weight, c, m, hred, hmax, hw, hconj, hz, hc, hm, hscalar⟩ :=
    CarterGammaWholeIsotypicScalarR28.exists_whole_isotypic_scalar (V := V) (B := B)
      C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen
      a ha (Fintype.card F : ℝ) r Phi Psi A hPsi chi v hScope hOne hPositive
  have hmax' : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l) := by
    simpa only [hred.eq] using hmax
  obtain ⟨Slong, along, hLong⟩ := hCanonicalLongest l hred hmax'
  have hodd : ∀ i j, ¬Even (M i j) →
      ((Fintype.card F : ℝ) : ℂ) ^ a i = ((Fintype.card F : ℝ) : ℂ) ^ a j := by
    intro i j hij
    rw [ha i j hij]
  have hnorm := rawAB_norm C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen
    phi n0 Xi hext pin hproduct hcomm hG1 hG2 htwo hunramified hequal hirr hcusp
    hminus hn0 A param S alpha hWall
    (fun i => ((Fintype.card F : ℝ) : ℂ) ^ a i) hodd Psi hPsi
    l hred hmax' Slong along hLong
  let L : ℕ := ∑ t ∈ Finset.univ.filter (cs).IsReflection, weight t
  have hL : L = (l.map a).sum :=
    reflection_weight_sum C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen
      a weight hw hconj l hred hmax'
  have hLint : (L : ℤ) = ∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ) := by
    simp only [L, Nat.cast_sum]
  have hparamC (i : T) : (param i : ℂ) = (Fintype.card F : ℂ) ^ a i := by
    exact_mod_cast hparam i
  have hprod : (((l.map (fun i => (param i : ℝ))).prod : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ L := by
    rw [hL]
    exact product_parameters (Fintype.card F : ℂ) a param hparamC l
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨weight, c, m, hw, hconj, hz, hc, hm,
    CarterOppositionFullRadicalR28.radical_card C (standardLongest C longest)
      J hJ hminus hproduct pin, ?_⟩
  intro x hx
  have hv := LinearMap.congr_fun hnorm x
  change (((l.map (fun i => (param i : ℝ))).prod : ℝ) : ℂ) • (AB x) =
    ((Fintype.card F ^ C.coxeter.length opp : ℕ) : ℂ) •
      (((word (fun i => (A i).toLinearMap) l) ^ 2) x) at hv
  rw [hprod, hscalar x hx, ← hLint, Complex.ofReal_natCast, Nat.cast_pow,
    smul_smul] at hv
  have he : (Fintype.card F : ℂ) ^ C.coxeter.length opp *
      (Fintype.card F : ℂ) ^ ((L : ℤ) + c) =
      (Fintype.card F : ℂ) ^ L *
        (Fintype.card F : ℂ) ^ ((C.coxeter.length opp : ℤ) + c) := by
    rw [zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, zpow_natCast]
    ring
  rw [he, ← smul_smul] at hv
  exact (smul_right_injective CP (pow_ne_zero L hq)) hv

#check exists_whole_scalar

end Feit.CarterOppositeWholeScalarR28
