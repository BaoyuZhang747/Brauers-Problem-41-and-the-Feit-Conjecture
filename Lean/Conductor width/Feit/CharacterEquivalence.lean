import Feit.Ordinary
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equal irreducible ordinary characters give equivalent representations

The reverse direction is proved from character orthogonality for finite groups
over the complex numbers. Equivalence is the actual mathlib intertwining linear
equivalence, not a separate predicate on character functions.
-/

noncomputable section

namespace Feit

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Equal characters of irreducible complex representations of a finite group
give an actual representation equivalence. -/
theorem nonempty_representationEquiv_of_character_eq
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hchar : ρ.character = σ.character) : Nonempty (Representation.Equiv ρ σ) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  by_contra hnot
  have hcross := Representation.char_orthonormal σ ρ
  have hself := Representation.char_orthonormal ρ ρ
  have hrefl : Nonempty (Representation.Equiv ρ ρ) := ⟨.refl ρ⟩
  rw [← hchar] at hcross
  simp only [hrefl, ↓reduceIte, Nat.cast_one] at hself
  simp only [hnot, ↓reduceIte, Nat.cast_zero] at hcross
  exact one_ne_zero (hself.symm.trans hcross)

/-- Character equality and representation equivalence agree for irreducible
ordinary representations. -/
theorem character_eq_iff_nonempty_representationEquiv
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    ρ.character = σ.character ↔ Nonempty (Representation.Equiv ρ σ) := by
  constructor
  · exact nonempty_representationEquiv_of_character_eq ρ σ
  · rintro ⟨e⟩
    exact Representation.char_iso e

namespace OrdinaryIrreducibleCharacter

/-- Reverse to `character_eq_of_equiv`, for the concrete ordinary-character carrier. -/
theorem nonempty_equiv_of_character_eq {χ ψ : OrdinaryIrreducibleCharacter G}
    (hchar : χ.character = ψ.character) :
    Nonempty (Representation.Equiv χ.representation ψ.representation) := by
  letI : Representation.IsIrreducible χ.representation := χ.irreducible
  letI : Representation.IsIrreducible ψ.representation := ψ.irreducible
  exact nonempty_representationEquiv_of_character_eq χ.representation ψ.representation hchar

/-- A chosen actual intertwining linear equivalence from equality of characters. -/
def representationEquivOfCharacterEq {χ ψ : OrdinaryIrreducibleCharacter G}
    (hchar : χ.character = ψ.character) :
    Representation.Equiv χ.representation ψ.representation :=
  Classical.choice (nonempty_equiv_of_character_eq hchar)

end OrdinaryIrreducibleCharacter
end Feit
