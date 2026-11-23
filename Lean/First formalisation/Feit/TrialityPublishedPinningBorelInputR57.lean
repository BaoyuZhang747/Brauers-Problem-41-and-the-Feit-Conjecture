import Feit.TrialityPinnedWeylBorelInputR57

/-! Transport the SAME published prime-field Tits section to the literal
normalizer quotient before constructing the original Borel input. The
section is set-theoretic; no group-homomorphic splitting is asserted.
The original quotient identification and its section diagram are retained.
The ordinary rational Bruhat input remains the separate precise MT24.1
application on these same objects. All character/label/occurrence inputs
are unchanged. Source8/source69 supply the original pinned D4 interpretation;
this elementary transport constructs no new algebraic-group model. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityPublishedPinningBorelInputR57
open Representation CyclicAutomorphismAmbient
open ParabolicLeviProjectionR13 (inflate)
open TrialityOriginalBorelContextR55 (AmbientGeometry)
open TrialityFixedBorelGeometryR55 TrialityLiteralWeylQuotientR57

variable {A : Type*} [Group A]
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (g : AmbientGeometry F sigma)
  {W0 : Type*} (weyl : W0 ≃ Weyl g.T)
  (length0 : W0 → ℕ) (graph0 : Equiv.Perm W0)
  (hlen0 : ∀ w, length0 (graph0 w) = length0 w)
  (tits : W0 → Subgroup.normalizer (g.T : Set A))
  (hprime0 : ∀ w : W0, sigma (Subtype.val (tits w)) = Subtype.val (tits w))
  (hgraph0 : ∀ w : W0,
    gamma (Subtype.val (tits w)) = Subtype.val (tits (graph0 w)))
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "P" => fixedPart F g.B
local notation "L" => fixedPart F g.T
local notation "U" => fixedPart F g.U
local notation "N" => fixedPart F (Subgroup.normalizer (g.T : Set A))
local notation "hLP" => fixedPart_le F g.hTB
local notation "hUP" => fixedPart_le F g.hUB
local notation "hdis" => fixedPart_disjoint F g.T g.U g.hdis
local notation "hfactor" => fixed_factor F g.B g.T g.U g.hTB g.hUB g.hdis
  g.hfactor g.hFB g.hFT g.hFU

/-- Use the original section and quotient dictionary once. All four laws
on the literal quotient are derived by transport before the prior caller. -/
def original_input
    (hsection : ∀ w : W0, quotientMap g.T (tits w) = weyl w)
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
  let length : Weyl g.T → ℕ := fun w => length0 (weyl.symm w)
  let a : Equiv.Perm (Weyl g.T) := weyl.symm.trans (graph0.trans weyl)
  let lift : Weyl g.T → Subgroup.normalizer (g.T : Set A) :=
    fun w => tits (weyl.symm w)
  have hlen : ∀ w, length (a w) = length w := by
    intro w
    change length0 (weyl.symm (weyl (graph0 (weyl.symm w)))) =
      length0 (weyl.symm w)
    rw [weyl.symm_apply_apply]
    exact hlen0 (weyl.symm w)
  have hprime : ∀ w : Weyl g.T,
      sigma (Subtype.val (lift w)) = Subtype.val (lift w) := by
    intro w
    exact hprime0 (weyl.symm w)
  have hgraph : ∀ w : Weyl g.T,
      gamma (Subtype.val (lift w)) = Subtype.val (lift (a w)) := by
    intro w
    change gamma (Subtype.val (tits (weyl.symm w))) =
      Subtype.val (tits (weyl.symm (weyl (graph0 (weyl.symm w)))))
    rw [weyl.symm_apply_apply]
    exact hgraph0 (weyl.symm w)
  have hlift : ∀ w, quotientMap g.T (lift w) = w := by
    intro w
    change quotientMap g.T (tits (weyl.symm w)) = w
    exact (hsection (weyl.symm w)).trans (weyl.apply_symm_apply w)
  exact TrialityPinnedWeylBorelInputR57.original_input
    F sigma gamma f hF hcomm hbij g length a hlen lift hprime hgraph C chi
    hlift hOrdinaryBruhat hAmbient hBH principalSeries principalLabels hfield hocc
    recognition unipotentSeries labels principal_agrees hchi hC hI

end Feit.TrialityPublishedPinningBorelInputR57
