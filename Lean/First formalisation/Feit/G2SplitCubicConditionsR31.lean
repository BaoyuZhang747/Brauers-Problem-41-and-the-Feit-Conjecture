import Feit.LinearCharacterFifthFieldR21
import Feit.HeckePrescribedSplittingInputR28

/-! Elementary conditions for the original split cubic toral series.
The native relative index is retained. These deductions do not identify an
original group, character, relative A2 family or Hecke specialization. -/
noncomputable section
namespace Feit.G2SplitCubicConditionsR31

set_option Elab.async false

/-- The same split field size is a square in the negative-residue case. -/
theorem even_and_square_of_split_mod_three (p f : ℕ)
    (hp : p % 3 = 2) (hq : p ^ f % 3 = 1) :
    Even f ∧ IsSquare (p ^ f) := by
  have he : Even f := by
    rcases Nat.even_or_odd f with he | ho
    · exact he
    · obtain ⟨k, hk⟩ := ho
      have hk' : f = k + k + 1 := by omega
      have hb : p ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
      have hc : p ^ k % 3 = 0 ∨ p ^ k % 3 = 1 ∨ p ^ k % 3 = 2 := by omega
      rw [hk', pow_add, pow_add, pow_one, Nat.mul_mod (p ^ k * p ^ k) p 3, Nat.mul_mod (p ^ k) (p ^ k) 3, hp] at hq
      rcases hc with h | h | h <;> rw [h] at hq <;> norm_num at hq
  exact ⟨he, he.isSquare_pow p⟩

/-- A lift square in the subgroup suffices; the lift need not be involutive. -/
theorem power_mem_of_even {G : Type*} [Group G] (L : Subgroup G)
    (n : G) (hn : n ^ 2 ∈ L) (f : ℕ) (hf : Even f) : n ^ f ∈ L := by
  obtain ⟨k, hk⟩ := hf
  have he : f = 2 * k := by omega
  rw [he, pow_mul]
  exact L.pow_mem hn k

/-- The field is derived from this exact order-three line. -/
theorem linear_field_eq_cyclotomic_three {G : Type*} [Group G] [Finite G]
    (lam : G →* ℂˣ) (horder : orderOf lam = 3) :
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).field = cyclotomicField 3 := by
  change characterField (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character = _
  have hc : (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character =
      fun g => (lam g : ℂ) := by
    funext g
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character lam g
  rw [hc, linearCharacter_field_eq_cyclotomic,
    LinearCharacterFifthFieldR21.image_card_eq_orderOf, horder]

/-- Rational splitting conditions on the same native two-element index. -/
theorem a2_rational_conditions {S : Type*} [Fintype S]
    (M : CoxeterMatrix S) (hcard : Fintype.card S = 2)
    (ha2 : ∀ i j : S, i ≠ j → M i j = 3) (a : S → ℕ) :
    HeckePrescribedSplittingInputR28.NoExceptionalComponents M ∧
      HeckePrescribedSplittingInputR28.G2ParameterParity M a := by
  constructor
  · constructor
    · rintro ⟨e, _⟩
      have h := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin, hcard] at h
      omega
    · rintro ⟨e, _⟩
      have h := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin, hcard] at h
      omega
  · intro e he
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    have hm := he.1 0 1
    rw [ha2 _ _ hne] at hm
    norm_num [CoxeterMatrix.G₂] at hm

#check even_and_square_of_split_mod_three
#check power_mem_of_even
#check linear_field_eq_cyclotomic_three
#check a2_rational_conditions

end Feit.G2SplitCubicConditionsR31
