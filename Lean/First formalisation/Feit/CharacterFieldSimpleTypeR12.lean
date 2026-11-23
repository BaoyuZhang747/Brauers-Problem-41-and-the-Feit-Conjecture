import Feit.CharacterFieldMultiplicityR12
import Feit.ScalarExtensionHom
import Feit.BrauerRealisation

/-! All smaller-field simple modules supporting the SAME complex character
are equivalent. The proof uses actual coordinate Hom equations, not an
injective-map descent assumption or a prescribed-field realization input. -/
noncomputable section
namespace Feit.CharacterFieldSimpleTypeR12
open Representation CharacterFieldMultiplicityR12

variable {G : Type} [Group G] [Fintype G]

theorem scaled_pairing (f g : G → ℂ) (a b : ℂ) :
    characterInnerProduct (fun x => a * f x) (fun x => b * g x) =
      a * b * characterInnerProduct f g := by
  unfold characterInnerProduct
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

variable (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

include hχ in
theorem simple_equiv_of_nonzero_multiplicities
    (R : Representation k G (ι → k)) (S : Representation k G (κ → k))
    [IsIrreducible R] [IsIrreducible S]
    (hR : multiplicity k χ R ≠ 0) (hS : multiplicity k χ S ≠ 0) :
    Nonempty (Representation.Equiv R S) := by
  have hr := character_multiple_of_simple k χ hχ R hR
  have hs := character_multiple_of_simple k χ hχ S hS
  have hself : characterInnerProduct (χ : G → ℂ) (χ : G → ℂ) = 1 := by
    simpa only [Nat.cast_one, one_mul] using pairing_multiple χ 1
  have hp : characterInnerProduct (coordinateScalarExtension k.subtype R).character
      (coordinateScalarExtension k.subtype S).character =
      (multiplicity k χ R : ℂ) * (multiplicity k χ S : ℂ) := by
    rw [hr, hs, scaled_pairing, hself, mul_one]
  rw [characterInnerProduct_eq_finrank, finrank_intertwiningMap_map] at hp
  have hn : Module.finrank k (IntertwiningMap R S) ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hp
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hR)
      (Nat.cast_ne_zero.mpr hS)) hp.symm
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero
    (R := k) (M := IntertwiningMap R S)).mp (Nat.pos_of_ne_zero hn)
  exact ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩

theorem multiplicity_eq_of_equiv
    (R : Representation k G (ι → k)) (S : Representation k G (κ → k))
    (e : Representation.Equiv R S) : multiplicity k χ R = multiplicity k χ S := by
  have he : (coordinateScalarExtension k.subtype R).character =
      (coordinateScalarExtension k.subtype S).character := by
    funext g
    rw [coordinateScalarExtension_character, coordinateScalarExtension_character,
      Representation.char_iso e]
  have hp := congrArg (characterInnerProduct (χ : G → ℂ)) he
  rw [pairing_eq_multiplicity, pairing_eq_multiplicity] at hp
  exact_mod_cast hp

include hχ in
theorem simple_multiplicity_zero_or_eq
    (R : Representation k G (ι → k)) (S : Representation k G (κ → k))
    [IsIrreducible R] [IsIrreducible S] (hR : multiplicity k χ R ≠ 0) :
    multiplicity k χ S = 0 ∨ multiplicity k χ S = multiplicity k χ R := by
  by_cases hS : multiplicity k χ S = 0
  · exact Or.inl hS
  · obtain ⟨e⟩ := simple_equiv_of_nonzero_multiplicities k χ hχ R S hR hS
    exact Or.inr (multiplicity_eq_of_equiv k χ R S e).symm

end Feit.CharacterFieldSimpleTypeR12
