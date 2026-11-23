import Feit.CharacterEquivalence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A nonzero intertwiner from equality with an irreducible character

Only the source representation is assumed irreducible. Character inner products
produce a nonzero equivariant map, and equality of degrees makes its injection
an actual representation equivalence.
-/

noncomputable section

namespace Feit

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Equality with an irreducible character makes the intertwining space
one-dimensional, without assuming the target irreducible. -/
theorem finrank_intertwining_eq_one_of_character_eq
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (hchar : ρ.character = σ.character) :
    Module.finrank ℂ (Representation.IntertwiningMap ρ σ) = 1 := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcross := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have hself := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [← hchar] at hcross
  rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one] at hself
  have hcast : (Module.finrank ℂ (Representation.IntertwiningMap ρ σ) : ℂ) = 1 :=
    hcross.symm.trans hself
  exact_mod_cast hcast

/-- A character equal to an irreducible character admits a nonzero intertwiner
from that irreducible representation. -/
theorem exists_nonzero_intertwining_of_character_eq
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (hchar : ρ.character = σ.character) :
    ∃ f : Representation.IntertwiningMap ρ σ, f ≠ 0 := by
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
  rw [finrank_intertwining_eq_one_of_character_eq ρ σ hchar]
  exact Nat.zero_lt_one

/-- In the character-equivalence converse, irreducibility is needed on only
one of the representations. -/
theorem nonempty_representationEquiv_of_character_eq_of_irreducible_left
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (hchar : ρ.character = σ.character) :
    Nonempty (Representation.Equiv ρ σ) := by
  obtain ⟨f, hf⟩ := exists_nonzero_intertwining_of_character_eq ρ σ hchar
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hdim : Module.finrank ℂ V = Module.finrank ℂ W := by
    have h := congrFun hchar 1
    simp only [Representation.char_one] at h
    exact_mod_cast h
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mp hinj
  exact ⟨f.ofBijective ⟨hinj, hsurj⟩⟩

end Feit
