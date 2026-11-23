import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Actual subgroup-index and field-containment consequences of a finite
cyclic Galois group. These supply the group-theoretic step in the higher
2- and 3-primary conductor bounds of `exc:e7-two-prime-carrier`. -/

noncomputable section
namespace Feit.CyclicFieldDegreeContainment

theorem subgroup_eq_power_range {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (H : Subgroup G) : H = (powMonoidHom H.index : G →* G).range := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rintro x ⟨g, rfl⟩
    exact H.pow_index_mem g
  · rw [IsCyclic.card_powMonoidHom_range, Nat.gcd_eq_right H.index_dvd_card,
      ← H.card_mul_index, Nat.mul_div_cancel _
        (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H)))]

/-- In a finite cyclic group, divisibility of subgroup indices reverses
inclusion. The subgroup itself, not an abstract cardinal surrogate, occurs. -/
theorem subgroup_le_of_index_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (H J : Subgroup G) (h : H.index ∣ J.index) : J ≤ H := by
  letI : CommGroup G := IsCyclic.commGroup
  rw [subgroup_eq_power_range J, subgroup_eq_power_range H]
  rintro x ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := h
  exact ⟨g ^ k, by simp only [powMonoidHom_apply, hk, pow_mul, pow_right_comm]⟩

/-- Intermediate fields of a finite cyclic Galois extension are ordered by
divisibility of their actual degrees over the base. -/
theorem intermediate_le_of_finrank_dvd
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] [IsCyclic Gal(E/K)]
    (F L : IntermediateField K E)
    (h : Module.finrank K F ∣ Module.finrank K L) : F ≤ L := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.finrank_eq_fixingSubgroup_index] at h
  have hs := subgroup_le_of_index_dvd F.fixingSubgroup L.fixingSubgroup h
  simpa only [IsGalois.fixedField_fixingSubgroup] using
    IntermediateField.fixedField_le hs

end Feit.CyclicFieldDegreeContainment
