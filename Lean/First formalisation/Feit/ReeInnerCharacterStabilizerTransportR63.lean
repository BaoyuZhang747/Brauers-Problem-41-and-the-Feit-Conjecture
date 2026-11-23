import Feit.ReeFullGeneratorFieldRecognitionTransportR63
import Feit.CyclicCharacterStabilizerR12

/-! The actual character stabilizer in the FULL cyclic group is preserved by
one inner change of coordinates on the SAME group. The character stays fixed;
no target-cardinality, character-fixedness or selected-generator input is used. -/
noncomputable section
set_option Elab.async false

namespace Feit.ReeInnerCharacterStabilizerTransportR63
open CyclicCharacterStabilizerR12
open ReeFullGeneratorFieldRecognitionTransportR63

variable {N : Type} [Group N]

private theorem character_action_congr (a : N) (g : MulAut N) (chi : Irr N) :
    Irr.automorphism (MulAut.congr (MulAut.conj a) g) chi =
      Irr.automorphism g chi := by
  have hconj : MulAut.congr (MulAut.conj a) g =
      MulAut.conj a * g * (MulAut.conj a)⁻¹ := by
    apply MulEquiv.ext
    intro x
    rfl
  rw [hconj]
  simpa only [map_inv, inv_inv] using
    (inner_conjugate_character g (a⁻¹) chi)

/-- Restrict the SAME full cyclic transport to the actual stabilizer of chi. -/
def stabilizerEquiv (a : N) (phi : MulAut N) (chi : Irr N) :
    stabilizer phi chi ≃ stabilizer (MulAut.congr (MulAut.conj a) phi) chi :=
  Equiv.subtypeEquiv (cyclicEquiv (MulAut.conj a) phi).toEquiv (by
    intro t
    change (Irr.automorphism t.val chi = chi) ↔
      (Irr.automorphism (cyclicEquiv (MulAut.conj a) phi t).val chi = chi)
    rw [cyclicEquiv_val, character_action_congr])

/-- Full-generator stabilizer cardinality is unchanged for the SAME chi. -/
theorem stabilizer_card (a : N) (phi : MulAut N) (chi : Irr N) :
    Nat.card (stabilizer phi chi) =
      Nat.card (stabilizer (MulAut.congr (MulAut.conj a) phi) chi) :=
  Nat.card_congr (stabilizerEquiv a phi chi)

end Feit.ReeInnerCharacterStabilizerTransportR63
