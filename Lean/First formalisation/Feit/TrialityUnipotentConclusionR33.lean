import Feit.MatchedPairJointCharactersR33
import Feit.TrialityC4MatchedPairR33
import Feit.OrdinaryFieldOriginalBaseExplicitR33

/-! The original triality conclusion retains the literal semidirect product,
the prescribed character and the same constructed matched pair. This is an
output structure, not an independent source premise. The character witnesses
are attached to that very pair, so its Galois compatibility is not lost by
passing to an abstract realization. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentConclusionR33
open CyclicAutomorphismAmbient

variable {S : Type*} [Group S] [Finite S]

/-- All clauses on the same original ambient group and same matched pair. -/
structure Witness (phi : MulAut S) (chi : Irr S)
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) where
  lower : Subgroup (Ambient phi)
  pair : CyclotomicMatchedPairData (normal phi) lower
    (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
    (conjugationImage (normal phi))
  lower_card : Nat.card (normal phi ⊓ lower : Subgroup (Ambient phi)) = 4
  lower_cyclic : IsCyclic (normal phi ⊓ lower : Subgroup (Ambient phi))
  alpha_degree : pair.alpha.degree = 1
  alpha_faithful : Function.Injective pair.alpha.character
  alpha_field : pair.alpha.field = cyclotomicField 4
  characters : MatchedPairJointCharactersR33.Witnesses pair hBA (hBH lower)
  action_image : (conjugationImage (normal phi)).map
    (MulAut.congr (normalEquiv phi).symm).toMonoidHom = characterStabilizer chi

variable {phi : MulAut S} {chi : Irr S}
  {hBA : BrauerRealisationInput (Ambient phi)}
  {hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H}

/-- Attach the actual characters constructed from this very pair. -/
def ofPair (H : Subgroup (Ambient phi))
    (P : CyclotomicMatchedPairData (normal phi) H
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi)))
    (hcard : Nat.card (normal phi ⊓ H : Subgroup (Ambient phi)) = 4)
    (hcyclic : IsCyclic (normal phi ⊓ H : Subgroup (Ambient phi)))
    (hdegree : P.alpha.degree = 1) (hfaithful : Function.Injective P.alpha.character)
    (hfield : P.alpha.field = cyclotomicField 4)
    (haction : (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom = characterStabilizer chi) :
    Witness phi chi hBA hBH where
  lower := H
  pair := P
  lower_card := hcard
  lower_cyclic := hcyclic
  alpha_degree := hdegree
  alpha_faithful := hfaithful
  alpha_field := hfield
  characters := Classical.choice (MatchedPairJointCharactersR33.exists_witnesses P hBA (hBH H))
  action_image := haction

/-- The realization uses the exact pair recorded in the original conclusion. -/
def Witness.realization (W : Witness phi chi hBA hBH) :
    CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) where
  ambient := Ambient phi
  normal := normal phi
  lower := W.lower
  normalEquiv := (normalEquiv phi).symm
  actionGroup := conjugationImage (normal phi)
  pair := W.pair
  action_image := W.action_image

theorem Witness.upper_affords_original (W : Witness phi chi hBA hBH) (g : S) :
    (W.pair.upper.character (SemidirectProduct.inl g) : ℂ) = chi g := by
  have h := W.pair.upper_affords (normalEquiv phi g)
  change (W.pair.upper.character (SemidirectProduct.inl g) : ℂ) =
    chi.realization.character ((normalEquiv phi).symm (normalEquiv phi g)) at h
  simpa only [MulEquiv.symm_apply_apply, Irr.realization_character] using h

theorem Witness.upper_restrict_original (W : Witness phi chi hBA hBH) (g : S) :
    W.characters.X (SemidirectProduct.inl g) = chi g := by
  have h := W.characters.upper_normal (normalEquiv phi g)
  change W.characters.X (SemidirectProduct.inl g) =
    chi.realization.character ((normalEquiv phi).symm (normalEquiv phi g)) at h
  simpa only [MulEquiv.symm_apply_apply, Irr.realization_character] using h

end Feit.TrialityUnipotentConclusionR33
