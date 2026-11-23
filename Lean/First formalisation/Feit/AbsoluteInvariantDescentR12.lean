import Feit.ScalarExtensionHom
import Feit.CharacterHom
import Feit.ModularInvariantProjectiveOperators

/-! Actual equivalences over the given field are recovered from the
scalar-extended characters. The normal representation is already a simple
model over that field; no character-field realization is assumed here. -/
noncomputable section
namespace Feit.AbsoluteInvariantDescentR12

variable {K G I : Type*} [Field K] [Group G] [Fintype G]
  [Fintype I] [DecidableEq I] (φ : K →+* ℂ)
  (R S : Representation K G (I → K))
  [Representation.IsIrreducible R]
  [Representation.IsIrreducible (coordinateScalarExtension φ R)]

theorem equiv_of_scalarExtension_character
    (hchar : (coordinateScalarExtension φ R).character =
      (coordinateScalarExtension φ S).character) :
    Nonempty (Representation.Equiv R S) := by
  have hd : Module.finrank K (Representation.IntertwiningMap R S) = 1 := by
    rw [← finrank_intertwiningMap_map φ R S]
    exact finrank_intertwining_eq_one_of_character_eq _ _ hchar
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp
    (show 0 < Module.finrank K (Representation.IntertwiningMap R S) by
      rw [hd]; exact Nat.zero_lt_one)
  have hi : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp hi
  exact ⟨f.ofBijective ⟨hi, hs⟩⟩

section Normal
variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (ρ : Representation K N (I → K))
  [Representation.IsIrreducible ρ]
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]

theorem invariant_equiv
    (hinv : ∀ a : A, ∀ n : N,
      (coordinateScalarExtension φ ρ).character (conjugationAction N a n) =
        (coordinateScalarExtension φ ρ).character n) :
    ∀ a : A, Nonempty (Representation.Equiv ρ
      (ρ.comp (conjugationAction N a).toMonoidHom)) := by
  classical
  letI : Fintype N := Fintype.ofFinite N
  intro a
  apply equiv_of_scalarExtension_character φ ρ
  funext n
  exact (hinv a n).symm
end Normal
end Feit.AbsoluteInvariantDescentR12
