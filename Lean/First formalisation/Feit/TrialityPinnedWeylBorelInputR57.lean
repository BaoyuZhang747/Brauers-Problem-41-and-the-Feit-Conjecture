import Feit.TrialityLiteralWeylBorelInputR57
import Feit.TrialityPinnedQuotientActionR57

/-! The same original Borel input with its quotient action derived from
its pinned section. Torus stability is the original g.hFT. The prime-field
and graph identities imply the F-image of every pinned lift, and the
literal quotient kernel then gives normalizer stability and the entire
quotient-action diagram. No independent hFN or hquotientF is supplied.
All ordinary Bruhat, character, label and occurrence inputs are unchanged.
The actual algebraic torus/Weyl/pinning interpretation remains explicit;
the normalizer is N_A(T)^F, never N_{A^F}(T^F). -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityPinnedWeylBorelInputR57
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

/-- Feed the existing original input once, deriving both universal
normalizer laws from the same stable torus and pinned quotient section. -/
def original_input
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
  have hp : ∀ w, F (lift w : A) = (lift (a w) : A) :=
    TrialityPinnedQuotientActionR57.pinned_image g.T F a lift
      sigma gamma f hF hprime hgraph
  have hn := TrialityPinnedQuotientActionR57.normalizer_stable
    g.T F a lift hlift g.hFT hp
  have hq := TrialityPinnedQuotientActionR57.quotient_image
    g.T F a lift hlift g.hFT hp
  exact TrialityLiteralWeylBorelInputR57.original_input
    F sigma gamma f hF hcomm hbij g length a hlen lift hprime hgraph C chi
    hn hq hlift hOrdinaryBruhat hAmbient hBH principalSeries principalLabels
    hfield hocc recognition unipotentSeries labels principal_agrees hchi hC hI

end Feit.TrialityPinnedWeylBorelInputR57
