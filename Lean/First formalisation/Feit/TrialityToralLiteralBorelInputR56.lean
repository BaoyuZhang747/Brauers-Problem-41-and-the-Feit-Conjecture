import Feit.TrialityTrivialLiteralBorelR56
import Feit.TrialityToralBruhatCoverageR56

/-! The original literal-Borel input on canonical toral cosets Q=W.
The normalizer here is literally N_A(T)^F inside A^F, and its torus kernel
is literally T^F. Ordinary Bruhat coverage by that normalizer is converted
to the SAME prescribed pinned section by the accepted toral theorem.
No arbitrary coset/minimum structure or chosen-section coverage is supplied.
The actual absolute Weyl/graph/length, normalizer quotient, pinning and
published ordinary Bruhat interpretation remain explicit original inputs.
All character, principal/cuspidal labels and occurrence data are unchanged;
the existing odd/even consumers take their original cusp raw inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityToralLiteralBorelInputR56
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityOriginalBorelContextR55 (AmbientGeometry)
open TrialityFixedBorelGeometryR55 TrialityToralBruhatCoverageR56

variable {A W : Type*} [Group A] [Group W]
  (length : W → ℕ) (a : Equiv.Perm W)
  (hlen : ∀ w, length (a w) = length w)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (a w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (g : AmbientGeometry F sigma)
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "P" => fixedPart F g.B
local notation "L" => fixedPart F g.T
local notation "U" => fixedPart F g.U
local notation "N" => fixedPart F (Subgroup.normalizer g.T)
local notation "D" => toralCosets length a hlen
local notation "rep" => representative D F sigma gamma f hF lift hprime hgraph
local notation "hLP" => fixedPart_le F g.hTB
local notation "hUP" => fixedPart_le F g.hUB
local notation "hdis" => fixedPart_disjoint F g.T g.U g.hdis
local notation "hfactor" => fixed_factor F g.B g.T g.U g.hTB g.hUB g.hdis
  g.hfactor g.hFB g.hFT g.hFU

/-- One constructor for the retained raw input. The chosen-section Bruhat
field is derived from the actual normalizer quotient and ordinary coverage. -/
def original_input
    (pi : (N) →* W)
    (hkernel : pi.ker = (L).subgroupOf (N))
    (hfixed : ∀ n : N, a (pi n) = pi n)
    (hnormalizer : ∀ w (hw : a w = w), rep w hw ∈ (N))
    (hquotient : ∀ w (hw : a w = w), pi ⟨rep w hw, hnormalizer w hw⟩ = w)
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
    TrialityTrivialLiteralBorelR56.RawInput (W := W) (Q := W)
      F sigma gamma f g C chi where
  «D» := toralCosets length a hlen
  hF := hF
  hcomm := hcomm
  hbij := hbij
  lift := lift
  hprime := hprime
  hgraph := hgraph
  hBruhat := TrialityToralBruhatCoverageR56.pinned_bruhat
    length a hlen F sigma gamma f hF lift hprime hgraph
    P L N (fixedPart_le F g.hTB) pi hkernel hfixed hnormalizer hquotient
    hOrdinaryBruhat
  hAmbient := hAmbient
  hBH := hBH
  principalSeries := principalSeries
  principalLabels := principalLabels
  hfield := hfield
  hocc := hocc
  recognition := recognition
  unipotentSeries := unipotentSeries
  labels := labels
  principal_agrees := principal_agrees
  hchi := hchi
  hC := hC
  hI := hI

end Feit.TrialityToralLiteralBorelInputR56
