import Feit.E6O8OriginalFullActorR44
import Feit.CharacterTransport

/-! Attach the SAME original irreducible character to the actual embedded
normal group of its full regular actor. The normal character is constructed
by the retained representation pullback; its full-actor invariance and
trace back to the original chi are derived. This is the character input and
output attachment for OriginalActorMatched, not a new character hypothesis.
-/

noncomputable section
set_option Elab.async false
namespace Feit.E6O8OriginalCharacterAttachmentR44
open E6O8OriginalFullActorR44 SelectorStabilizerGeometryR2

variable {N V E O : Type} [Group N] [Group V] [Group E] [Group O]
  (j : N →* V) (c : V →* MulAut N) (rho : E →* MulAut V)
  (b : E →* MulAut N) (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))
  (chi : Irr N)

def normalCharacter : Irr (normal j c rho b hj hc hb chi) :=
  Irr.ofOrdinary (chi.realization.pullbackOfEquiv
    (normalEquiv j c rho b hj hc hb chi).symm)

@[simp] theorem normalCharacter_apply (x : normal j c rho b hj hc hb chi) :
    normalCharacter j c rho b hj hc hb chi x =
      chi ((normalEquiv j c rho b hj hc hb chi).symm x) :=
  congrFun chi.realization_character _

theorem normalCharacter_invariant (a : actor j c rho b hj hc hb chi)
    (x : normal j c rho b hj hc hb chi) :
    normalCharacter j c rho b hj hc hb chi
      (conjugationAction (normal j c rho b hj hc hb chi) a x) =
        normalCharacter j c rho b hj hc hb chi x := by
  obtain ⟨n, rfl⟩ := (normalEquiv j c rho b hj hc hb chi).surjective x
  rw [normal_conjugation, normalCharacter_apply, normalCharacter_apply,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact automorphisms_fixed chi
    ⟨RegularSemilinearExtensionR8.action j c rho b hj hc hb a.val, a.property⟩ n

theorem original_trace (x : normal j c rho b hj hc hb chi) :
    (normalCharacter j c rho b hj hc hb chi).realization.character x =
      chi.realization.character ((normalEquiv j c rho b hj hc hb chi).symm x) := by
  rw [Irr.realization_character, normalCharacter_apply, Irr.realization_character]

variable (pi : MulAut N →* O) (hker : pi.ker = c.range)
  (hsurj : Function.Surjective (pi.comp b))

/-- The native matched output returns to the original chi and its FULL stabilizer. -/
def originalRealization
    (P : CyclotomicMatchedPairRealization (normal j c rho b hj hc hb chi)
      (normalCharacter j c rho b hj hc hb chi).realization
      (conjugationImage (normal j c rho b hj hc hb chi))) :
    CyclotomicMatchedPairRealization N chi.realization (automorphisms chi) :=
  E6O8OriginalFullActorR44.originalRealization j c rho b hj hc hb chi pi hker hsurj
    (normalCharacter j c rho b hj hc hb chi).realization
    (original_trace j c rho b hj hc hb chi) P

@[simp] theorem originalRealization_lower_field
    (P : CyclotomicMatchedPairRealization (normal j c rho b hj hc hb chi)
      (normalCharacter j c rho b hj hc hb chi).realization
      (conjugationImage (normal j c rho b hj hc hb chi))) :
    (originalRealization j c rho b hj hc hb chi pi hker hsurj P).pair.alpha.field =
      P.pair.alpha.field := rfl

end Feit.E6O8OriginalCharacterAttachmentR44
