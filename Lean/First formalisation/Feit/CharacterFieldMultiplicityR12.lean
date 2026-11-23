import Feit.CharacterFieldSimpleProjectorR12
import Feit.CharacterHom
import Feit.SimpleRepresentationClasses

/-! The actual complex multiplicity detects the prescribed-field projector.
For a simple smaller-field representation, nonzero multiplicity forces the
entire complexification to be the corresponding homogeneous character. -/
noncomputable section
namespace Feit.CharacterFieldMultiplicityR12
open Representation CharacterFieldProjectorR12

variable {G : Type} [Group G] [Fintype G]

theorem irreducible_of_equiv {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {R : Representation ℂ G V}
    {S : Representation ℂ G W} [IsIrreducible R] (e : Representation.Equiv R S) :
    IsIrreducible S := by
  apply (Representation.irreducible_iff_isSimpleModule_asModule S).mpr
  exact (SimpleRepresentationClasses.moduleEquivOfEquiv e).isSimpleModule_iff.mp inferInstance

theorem irreducible_of_irr_character {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (χ : Irr G) (R : Representation ℂ G V)
    (hc : R.character = (χ : G → ℂ)) : IsIrreducible R := by
  letI : IsIrreducible χ.realization.representation := χ.realization.irreducible
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    χ.realization.representation R (χ.realization_character.trans hc.symm)
  exact irreducible_of_equiv e

variable (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)
  {ι : Type} [Fintype ι] [DecidableEq ι]

def multiplicity (R : Representation k G (ι → k)) : ℕ :=
  Module.finrank ℂ (IntertwiningMap χ.realization.representation
    (coordinateScalarExtension k.subtype R))

theorem pairing_eq_multiplicity (R : Representation k G (ι → k)) :
    characterInnerProduct (χ : G → ℂ)
      (coordinateScalarExtension k.subtype R).character = (multiplicity k χ R : ℂ) := by
  rw [← Irr.realization_character]
  exact characterInnerProduct_eq_finrank χ.realization.representation _

theorem pairing_multiple (m : ℕ) :
    characterInnerProduct (χ : G → ℂ) (fun g => (m : ℂ) * χ g) = (m : ℂ) := by
  letI : IsIrreducible χ.realization.representation := χ.realization.irreducible
  have hs : characterInnerProduct (χ : G → ℂ) (χ : G → ℂ) = 1 := by
    rw [← Irr.realization_character]
    change characterInnerProduct χ.realization.representation.character
      χ.realization.representation.character = 1
    rw [characterInnerProduct_eq_finrank, IsIrreducible.finrank_intertwiningMap_self,
      Nat.cast_one]
  calc
    _ = (m : ℂ) * characterInnerProduct (χ : G → ℂ) (χ : G → ℂ) := by
      unfold characterInnerProduct
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      ring
    _ = _ := by rw [hs, mul_one]

theorem multiplicity_zero_of_operator_zero (R : Representation k G (ι → k))
    (hz : operator k χ hχ R = 0) : multiplicity k χ R = 0 := by
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have ht := IsotypicCharacterProjectorR2.trace_operator
    χ.realization.representation (coordinateScalarExtension k.subtype R)
  rw [← operator_extension k χ hχ R, hz, map_zero, map_zero] at ht
  have hd : χ.realization.representation.character 1 ≠ 0 := by
    change χ.realization.character 1 ≠ 0
    rw [Irr.realization_character, Irr.apply_one]
    exact Nat.cast_ne_zero.mpr χ.degree_pos.ne'
  rw [Representation.card_inv_mul_sum_char_mul_char_eq_finrank] at ht
  have hp := (mul_eq_zero.mp ht.symm).resolve_left hd
  change (multiplicity k χ R : ℂ) = 0 at hp
  exact_mod_cast hp

include hχ in
theorem character_multiple_of_simple (R : Representation k G (ι → k))
    [IsIrreducible R] (hm : multiplicity k χ R ≠ 0) :
    (coordinateScalarExtension k.subtype R).character =
      fun g => (multiplicity k χ R : ℂ) * χ g := by
  have hn : operator k χ hχ R ≠ 0 := by
    intro hz
    exact hm (multiplicity_zero_of_operator_zero k χ hχ R hz)
  have ho := CharacterFieldSimpleProjectorR12.operator_eq_one_of_simple k χ hχ R hn
  obtain ⟨m, hc⟩ := CharacterFieldSimpleProjectorR12.exists_character_multiple k χ hχ R ho
  have hp := pairing_eq_multiplicity k χ R
  rw [hc, pairing_multiple] at hp
  have he : m = multiplicity k χ R := by exact_mod_cast hp
  simpa only [he] using hc

include hχ in
theorem character_eq_of_multiplicity_one
    (R : Representation k G (ι → k)) [IsIrreducible R]
    (hm : multiplicity k χ R = 1) :
    (coordinateScalarExtension k.subtype R).character = (χ : G → ℂ) := by
  have hc := character_multiple_of_simple k χ hχ R (by omega)
  simpa only [hm, Nat.cast_one, one_mul] using hc

end Feit.CharacterFieldMultiplicityR12
