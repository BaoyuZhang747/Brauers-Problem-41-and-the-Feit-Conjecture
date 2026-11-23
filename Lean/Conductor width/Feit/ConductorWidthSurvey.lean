import Feit.ConductorWidthBasic
import Feit.NormalizedMackeyRestriction

/-! Precise short comparison consequences: degree-one induction of degree
greater than one is imprimitive, and odd conductor gives 2-rationality in
the literal prime-to-two cyclotomic-field convention. -/

noncomputable section
namespace Feit.ConductorWidth

variable {G : Type*} [Group G] [Finite G]

theorem not_primitive_of_linear_induction (χ : OrdinaryIrreducibleCharacter G)
    (hd : 1 < χ.degree) (H : Subgroup G) (ψ : OrdinaryIrreducibleCharacter H)
    (hψ : ψ.degree = 1) (he : χ.character = inducedCharacterFunction H ψ.character) :
    ¬ χ.IsPrimitive := by
  have hproper : H ≠ ⊤ := by
    intro htop
    have h := congrFun he 1
    rw [χ.character_one, NormalizedMackeyRestriction.induced_degree, hψ] at h
    have hi : H.index = 1 := htop ▸ Subgroup.index_top
    rw [hi] at h
    have hχ : χ.degree = 1 := by exact_mod_cast h
    omega
  exact fun hprim => hprim ⟨H, hproper, ψ, he⟩

/-- 2-rationality as containment of all values in a cyclotomic field of
odd order. This definition does not presume a character's group order. -/
def IsTwoRational (f : G → ℂ) : Prop :=
  ∃ m : ℕ, Odd m ∧ characterField f ≤ cyclotomicField m

theorem twoRational_of_odd_conductor (χ : OrdinaryIrreducibleCharacter G)
    (hc : Odd (characterConductor χ.character)) : IsTwoRational χ.character :=
  ⟨characterConductor χ.character, hc, le_cyclotomicField_conductor χ.hasCyclotomicConductor⟩

/-- Equivalence with the convention in Thiel's introduction. -/
theorem twoRational_iff_odd_conductor (χ : OrdinaryIrreducibleCharacter G) :
    IsTwoRational χ.character ↔ Odd (characterConductor χ.character) := by
  constructor
  · rintro ⟨m, hm, hfield⟩
    have hmpos : 0 < m := by
      have hm0 : m ≠ 0 := by intro he; simpa [he] using hm
      omega
    exact hm.of_dvd_nat (conductor_dvd_cyclotomic_index hmpos hfield)
  · exact twoRational_of_odd_conductor χ

theorem twoRational_values (χ : OrdinaryIrreducibleCharacter G)
    (hc : Odd (characterConductor χ.character)) :
    ∃ m : ℕ, Odd m ∧ ∀ g : G, χ.character g ∈ cyclotomicField m := by
  obtain ⟨m, hm, hfield⟩ := twoRational_of_odd_conductor χ hc
  exact ⟨m, hm, fun g => hfield (mem_characterField χ.character g)⟩

end Feit.ConductorWidth
