import Feit.Conductor

/-! The literal cyclotomic-base split in `exc:local-global-extension`:
divisibility by four supplies i; otherwise the same complex subfield has an
odd cyclotomic index. These are equalities of the actual complex fields. -/

noncomputable section
namespace Feit

theorem cyclotomicField_two_mul_of_odd {m : ℕ} (hm : Odd m) :
    cyclotomicField (2 * m) = cyclotomicField m := by
  let : NeZero m := ⟨hm.pos.ne'⟩
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq
    (cyclotomicField_le_of_dvd (dvd_mul_left m 2))
  rw [cyclotomicField_finrank, cyclotomicField_finrank,
    Nat.totient_two_mul_of_odd hm]

theorem I_mem_cyclotomicField_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    Complex.I ∈ cyclotomicField n :=
  cyclotomicField_le_of_dvd hn
    (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one)

theorem cyclotomicField_eq_odd_index_of_not_four_dvd {n : ℕ} (hn : ¬4 ∣ n) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ Odd n₀ ∧ cyclotomicField n = cyclotomicField n₀ := by
  obtain he | ho := Nat.even_or_odd n
  · obtain ⟨k, rfl⟩ := he.two_dvd
    have hk : Odd k := Nat.not_even_iff_odd.mp (by
      intro he
      obtain ⟨l, rfl⟩ := he.two_dvd
      apply hn
      exact ⟨l, by ring⟩)
    exact ⟨k, hk.pos, hk, cyclotomicField_two_mul_of_odd hk⟩
  · exact ⟨n, ho.pos, ho, rfl⟩

theorem cyclotomicField_I_mem_or_odd_index (n : ℕ) :
    Complex.I ∈ cyclotomicField n ∨
      ∃ n₀ : ℕ, 0 < n₀ ∧ Odd n₀ ∧ cyclotomicField n = cyclotomicField n₀ := by
  by_cases hn : 4 ∣ n
  · exact Or.inl (I_mem_cyclotomicField_of_four_dvd hn)
  · exact Or.inr (cyclotomicField_eq_odd_index_of_not_four_dvd hn)

end Feit
