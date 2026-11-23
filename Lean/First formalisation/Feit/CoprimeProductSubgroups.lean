import Mathlib.GroupTheory.PGroup

/-! Coordinate separation for actual subgroups of products of coprime-order
finite groups. This is the group-theoretic step in the two-prime orbit argument. -/

namespace Feit.CoprimeProductSubgroups

variable {G H : Type*} [Group G] [Group H]

theorem fst_one_mem (U : Subgroup (G × H))
    (hcard : (Nat.card G).Coprime (Nat.card H)) {x : G} {y : H}
    (hxy : (x, y) ∈ U) : (x, 1) ∈ U := by
  let k := Nat.chineseRemainder hcard 1 0
  have hx : x ^ (k : ℕ) = x := by
    simpa using (pow_eq_pow_iff_modEq.mpr
      (k.property.1.of_dvd (orderOf_dvd_natCard x)) : x ^ (k : ℕ) = x ^ 1)
  have hy : y ^ (k : ℕ) = 1 := by
    simpa using (pow_eq_pow_iff_modEq.mpr
      (k.property.2.of_dvd (orderOf_dvd_natCard y)) : y ^ (k : ℕ) = y ^ 0)
  simpa [Prod.pow_mk, hx, hy] using U.pow_mem hxy (k : ℕ)

theorem one_snd_mem (U : Subgroup (G × H))
    (hcard : (Nat.card G).Coprime (Nat.card H)) {x : G} {y : H}
    (hxy : (x, y) ∈ U) : (1, y) ∈ U := by
  have hf := fst_one_mem U hcard hxy
  simpa using U.mul_mem (U.inv_mem hf) hxy

/-- The subgroup itself, rather than just its cardinality, separates. -/
theorem eq_product (U : Subgroup (G × H))
    (hcard : (Nat.card G).Coprime (Nat.card H)) :
    U = (U.map (MonoidHom.fst G H)).prod (U.map (MonoidHom.snd G H)) := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  · rintro ⟨⟨x, hx, hxf⟩, ⟨y, hy, hys⟩⟩
    have hf := fst_one_mem U hcard hx
    have hs := one_snd_mem U hcard hy
    have he : (x.1, (1 : H)) * ((1 : G), y.2) = z := by
      ext <;> simp_all
    exact he ▸ U.mul_mem hf hs

end Feit.CoprimeProductSubgroups
