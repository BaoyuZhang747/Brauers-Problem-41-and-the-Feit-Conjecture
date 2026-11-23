import Feit.TrialityPrincipalOriginalMatchedR33
import Feit.TrialityPositiveOriginalRawR44
import Feit.TrialityNegativeOriginalRawR44

/-! The original eight triality unipotent labels from their actual nonzero
principal-series occurrences. The ordered numeric multiplicity vector is
unnecessary: choose the same original label, transfer its rationality and
occurrence, and reuse the retained R33 principal construction. Both cusp
branches and their raw inputs are unchanged. This matches source139[69]
six_occurrences without claiming an ordering of the six multiplicities. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityUnipotentOccurrenceAllR55
open Representation CyclicAutomorphismAmbient
open scoped MatrixGroups
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32
open TrialityPrincipalOriginalMatchedR33
open TrialityPositiveOriginalRawR44 TrialityNegativeOriginalRawR44

variable {A W Q K : Type*} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
  (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
  (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
  (dimension : K → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : K → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : K)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hBH : ∀ H : Subgroup
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)),
    BrauerRealisationInput H)

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)


variable (hdim : dimension k = 1)
  (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
  (principalSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F)))
  (principalLabels : Fin 6 ≃ principalSeries)
  (hfield : ∀ i, (principalLabels i).val.field = ⊥)
  (hocc : ∀ i, Feit.characterInnerProduct
    (Representation.ind P.subtype (inflate P L U hLP hUP hdis hfactor (rho k))).character
      ((principalLabels i).val : SkewFixedPoints.fixedSubgroup F → ℂ) ≠ 0)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition
    (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) (3 * f))
  (unipotentSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F)))
  (labels : (Fin 6 ⊕ Fin 2) ≃ unipotentSeries)
  (principal_agrees : ∀ i, (principalLabels i).val = (labels (Sum.inl i)).val)
  (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchi : chi ∈ unipotentSeries)
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (hC : C ≤ cyclotomicClosure) (hI : Complex.I ∈ C)

include source hP hL hU hdim hrho hfield hocc recognition principal_agrees hchi in
/-- Exact eight original labels in odd characteristic, including both cusps. -/
theorem original_odd_all_eight (p : ℕ)
    (F0 k0 L0 : Type*) [Field F0] [Fintype F0] [Field k0] [Finite k0]
    [Algebra F0 k0] [Algebra.IsAlgebraic F0 k0]
    [Field L0] [Algebra F0 L0] [Algebra.IsAlgebraic F0 L0] [IsAlgClosed L0]
    (positive : PositiveOddRaw (phi) f C hC hI (labels (Sum.inr 0)).val p F0 k0)
    (negative : NegativeOddRaw (phi) f C hC hI (labels (Sum.inr 1)).val p F0 k0 L0) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  let j := labels.symm ⟨chi,hchi⟩
  have he : (labels j).val = chi := congrArg Subtype.val (labels.apply_symm_apply ⟨chi,hchi⟩)
  rcases j with i | i
  · have hi : (principalLabels i).val = chi := (principal_agrees i).trans he
    have hrat : chi.field = ⊥ := by rw [← hi]; exact hfield i
    have hoc : Feit.characterInnerProduct
        (Representation.ind P.subtype
          (inflate P L U hLP hUP hdis hfactor (rho k))).character
        (chi : SkewFixedPoints.fixedSubgroup F → ℂ) ≠ 0 := by
      rw [← hi]
      exact hocc i
    exact original_odd_principal
      D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
      hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH
      hdim hrho chi hrat hoc recognition
      positive.embedding positive.embedding_injective
      (FiniteField.frobeniusAlgEquivOfAlgebraic F0 k0).toRingEquiv
      positive.frobenius positive.odd_characteristic
  · fin_cases i
    · have h := positive_odd_raw (phi) f recognition C hC hI
        (labels (Sum.inr 0)).val p hAmbient hBH F0 k0 positive
      have hc : (labels (Sum.inr 0)).val = chi := he
      rw [← hc]
      exact h
    · have h := negative_odd_raw (phi) f recognition C hC hI
        (labels (Sum.inr 1)).val hAmbient hBH p F0 k0 L0 negative
      have hc : (labels (Sum.inr 1)).val = chi := he
      rw [← hc]
      exact h

include source hP hL hU hdim hrho hfield hocc recognition principal_agrees hchi in
/-- Exact eight original labels in characteristic two, including both cusps. -/
theorem original_even_all_eight
    (F0 k0 : Type*) [Field F0] [Fintype F0] [Field k0] [Finite k0]
    [Algebra F0 k0] [CharP k0 2]
    (positive : PositiveEvenRaw (phi) f C hC hI (labels (Sum.inr 0)).val 2 F0 k0)
    (negative : NegativeEvenRaw (phi) f C hC hI (labels (Sum.inr 1)).val F0 k0) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  let j := labels.symm ⟨chi,hchi⟩
  have he : (labels j).val = chi := congrArg Subtype.val (labels.apply_symm_apply ⟨chi,hchi⟩)
  rcases j with i | i
  · have hi : (principalLabels i).val = chi := (principal_agrees i).trans he
    have hrat : chi.field = ⊥ := by rw [← hi]; exact hfield i
    have hoc : Feit.characterInnerProduct
        (Representation.ind P.subtype
          (inflate P L U hLP hUP hdis hfactor (rho k))).character
        (chi : SkewFixedPoints.fixedSubgroup F → ℂ) ≠ 0 := by
      rw [← hi]
      exact hocc i
    exact original_even_principal
      D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
      hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH
      hdim hrho chi hrat hoc recognition
      positive.embedding positive.embedding_injective
      (FiniteField.frobeniusAlgEquivOfAlgebraic F0 k0).toRingEquiv positive.frobenius
  · fin_cases i
    · have h := positive_even_raw (phi) f recognition C hC hI
        (labels (Sum.inr 0)).val 2 hAmbient hBH F0 k0 positive
      have hc : (labels (Sum.inr 0)).val = chi := he
      rw [← hc]
      exact h
    · have h := negative_even_raw (phi) f recognition C hC hI
        (labels (Sum.inr 1)).val hAmbient hBH F0 k0 negative
      have hc : (labels (Sum.inr 1)).val = chi := he
      rw [← hc]
      exact h

end Feit.TrialityUnipotentOccurrenceAllR55
