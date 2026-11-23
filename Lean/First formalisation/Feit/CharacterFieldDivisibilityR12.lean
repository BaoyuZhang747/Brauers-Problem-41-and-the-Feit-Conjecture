import Feit.CharacterFieldSimpleTypeR12
import Feit.SimpleCoordinateDecompositionR12

/-! A single actual simple prescribed-field constituent supplies a common
divisor of all complex multiplicities. Decompositions and the constituent
are constructed from the actual representations. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CharacterFieldDivisibilityR12
open Representation CharacterFieldMultiplicityR12 CharacterFieldSimpleTypeR12

variable {G : Type} [Group G] [Fintype G]
  (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pairing_sum {J : Type} [Fintype J] (f : J → G → ℂ) :
    characterInnerProduct (χ : G → ℂ) (fun g => ∑ j, f j g) =
      ∑ j, characterInnerProduct (χ : G → ℂ) (f j) := by
  unfold characterInnerProduct
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem multiplicity_sum (R : Representation k G (ι → k))
    {J : Type} [Fintype J] (d : J → ℕ)
    (S : ∀ j, Representation k G (Fin (d j) → k))
    (hc : R.character = fun g => ∑ j, (S j).character g) :
    multiplicity k χ R = ∑ j, multiplicity k χ (S j) := by
  have he : (coordinateScalarExtension k.subtype R).character =
      fun g => ∑ j, (coordinateScalarExtension k.subtype (S j)).character g := by
    funext g
    simp only [coordinateScalarExtension_character, hc, map_sum]
  have hp := congrArg (characterInnerProduct (χ : G → ℂ)) he
  rw [pairing_eq_multiplicity, pairing_sum] at hp
  simp_rw [pairing_eq_multiplicity] at hp
  exact_mod_cast hp

theorem exists_simple_support (R : Representation k G (ι → k))
    (hm : multiplicity k χ R ≠ 0) :
    ∃ (d : ℕ) (S : Representation k G (Fin d → k)),
      IsIrreducible S ∧ multiplicity k χ S ≠ 0 := by
  obtain ⟨n, d, S, hS, hc⟩ :=
    SimpleCoordinateDecompositionR12.exists_simple_coordinate_sum R
  have he := multiplicity_sum k χ R d S hc
  have hex : ∃ j, multiplicity k χ (S j) ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hm (he.trans (Finset.sum_eq_zero (fun j _ => hn j)))
  obtain ⟨j, hj⟩ := hex
  exact ⟨d j, S j, hS j, hj⟩

include hχ in
theorem simple_multiplicity_dvd
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Representation k G (κ → k)) [IsIrreducible S]
    (hS : multiplicity k χ S ≠ 0) (R : Representation k G (ι → k)) :
    multiplicity k χ S ∣ multiplicity k χ R := by
  obtain ⟨n, d, P, hP, hc⟩ :=
    SimpleCoordinateDecompositionR12.exists_simple_coordinate_sum R
  rw [multiplicity_sum k χ R d P hc]
  apply Finset.dvd_sum
  intro j _
  letI : IsIrreducible (P j) := hP j
  rcases simple_multiplicity_zero_or_eq k χ hχ S (P j) hS with hz | he
  · rw [hz]
    exact dvd_zero _
  · simpa only [he] using (dvd_refl (multiplicity k χ S))

end Feit.CharacterFieldDivisibilityR12
