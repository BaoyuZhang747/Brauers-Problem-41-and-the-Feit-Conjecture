import Feit.TrialityToralLiteralBorelInputR56
import Feit.TrialityLiteralWeylQuotientR57

/-! The original literal Borel input on the actual normalizer quotient.
The carrier W is N_A(T)/T. A pinned section takes values in this same
ambient normalizer and is a section of its quotient map. The fixed-point
projection, its torus kernel, its graph-fixed image and the chosen
representative's normalizer membership and quotient image are derived.
The same character, labels and occurrence data pass to the retained input.
Actual algebraic maximal-torus/Weyl/pinning interpretation, the universal
F quotient diagram and ordinary Bruhat coverage remain original inputs.
The normalizer is N_A(T)^F, never N_{A^F}(T^F). -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityLiteralWeylBorelInputR57
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityOriginalBorelContextR55 (AmbientGeometry)
open TrialityFixedBorelGeometryR55 TrialityToralBruhatCoverageR56
open TrialityLiteralWeylQuotientR57

variable {A : Type*} [Group A]
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (g : AmbientGeometry F sigma)
  (length : Weyl g.T → ℕ) (a : Equiv.Perm (Weyl g.T))
  (hlen : ∀ w, length (a w) = length w)
  (lift : Weyl g.T → Subgroup.normalizer (g.T : Set A))
  (hprime : ∀ w : Weyl g.T, sigma (Subtype.val (lift w)) = Subtype.val (lift w))
  (hgraph : ∀ w : Weyl g.T, gamma (Subtype.val (lift w)) = Subtype.val (lift (a w)))
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "P" => fixedPart F g.B
local notation "L" => fixedPart F g.T
local notation "U" => fixedPart F g.U
local notation "N" => fixedPart F (Subgroup.normalizer (g.T : Set A))
local notation "D" => toralCosets length a hlen
local notation "rep" => representative D F sigma gamma f hF
  (fun w => (lift w : A)) hprime hgraph
local notation "hLP" => fixedPart_le F g.hTB
local notation "hUP" => fixedPart_le F g.hUB
local notation "hdis" => fixedPart_disjoint F g.T g.U g.hdis
local notation "hfactor" => fixed_factor F g.B g.T g.U g.hTB g.hUB g.hdis
  g.hfactor g.hFB g.hFT g.hFU

/-- Populate the retained raw input from this SAME normalizer quotient
and pinned section, preserving every character and occurrence argument. -/
def original_input
    (hFN : ∀ n ∈ Subgroup.normalizer (g.T : Set A), F n ∈ Subgroup.normalizer (g.T : Set A))
    (hquotientF : ∀ n : Subgroup.normalizer (g.T : Set A),
      quotientMap g.T ⟨F (n : A), hFN n n.property⟩ = a (quotientMap g.T n))
    (hlift : ∀ w, quotientMap g.T (lift w) = w)
    (hOrdinaryBruhat : ∀ z : S, ∃ n : N, ∃ p r : P,
      z = (p : S) * (n : S) * (r : S))
    (hAmbient : BrauerRealisationInput
      (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
    (hBH : ∀ H : Subgroup
      (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)),
      BrauerRealisationInput H)
    (principalSeries : Set (Irr S))
    (principalLabels : Fin 6 ≃ principalSeries)
    (hfield : ∀ i, (principalLabels i).val.field = ⊥)
    (hocc : ∀ i, Feit.characterInnerProduct
      (Representation.ind (P).subtype
        (inflate P L U hLP hUP hdis hfactor
          (Representation.trivial ℂ L (Fin 1 → ℂ)))).character
      ((principalLabels i).val : S → ℂ) ≠ 0)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) (3 * f))
    (unipotentSeries : Set (Irr S))
    (labels : (Fin 6 ⊕ Fin 2) ≃ unipotentSeries)
    (principal_agrees : ∀ i, (principalLabels i).val = (labels (Sum.inl i)).val)
    (hchi : chi ∈ unipotentSeries)
    (hC : C ≤ cyclotomicClosure) (hI : Complex.I ∈ C) :
    TrialityTrivialLiteralBorelR56.RawInput (W := Weyl g.T) (Q := Weyl g.T)
      F sigma gamma f g C chi := by
  have hn (w : Weyl g.T) (hw : a w = w) : rep w hw ∈ (N) := by
    change (rep w hw : A) ∈ Subgroup.normalizer (g.T : Set A)
    rw [representative_val length a hlen F sigma gamma f hF
      (fun w => (lift w : A)) hprime hgraph w hw]
    exact (lift w).property
  have hq (w : Weyl g.T) (hw : a w = w) :
      fixedQuotient g.T F ⟨rep w hw, hn w hw⟩ = w := by
    have he : ambientHom F (Subgroup.normalizer (g.T : Set A))
        ⟨rep w hw, hn w hw⟩ = lift w := by
      apply Subtype.ext
      exact representative_val length a hlen F sigma gamma f hF
        (fun w => (lift w : A)) hprime hgraph w hw
    change quotientMap g.T
      (ambientHom F (Subgroup.normalizer (g.T : Set A)) ⟨rep w hw, hn w hw⟩) = w
    rw [he]
    exact hlift w
  exact TrialityToralLiteralBorelInputR56.original_input
    length a hlen F sigma gamma f hF hcomm hbij
    (fun w => (lift w : A)) hprime hgraph g C chi
    (fixedQuotient g.T F) (fixedQuotient_kernel g.T F)
    (fixedQuotient_graph_fixed g.T F a hFN hquotientF)
    hn hq hOrdinaryBruhat hAmbient hBH principalSeries principalLabels
    hfield hocc recognition unipotentSeries labels principal_agrees hchi hC hI

end Feit.TrialityLiteralWeylBorelInputR57
