import Feit.ModularBlockFullSupportR2

/-! Uniqueness of genuine block support on a nonzero actual module.
The proof uses primitive central idempotents and their literal action.
No block partition or arbitrary block-membership relation is supplied. -/

noncomputable section
namespace Feit.ModularBlocks

universe u

theorem primitive_eq_of_mul_ne_zero {A : Type*} [Ring A] {b c : A}
    (hb : IsPrimitiveCentralIdempotent b) (hc : IsPrimitiveCentralIdempotent c)
    (hne : b * c ≠ 0) : b = c := by
  have hi : IsIdempotentElem (b * c) := by
    change b * c * (b * c) = b * c
    calc
      b * c * (b * c) = b * b * (c * c) := by
        rw [mul_assoc, ← mul_assoc c, ← (hb.central.comm c).eq]
        simp only [mul_assoc]
      _ = b * c := by rw [hb.idempotent.eq, hc.idempotent.eq]
  have hz : IsMulCentral (b * c) := Set.mul_mem_center hb.central hc.central
  have hbb : (b * c) * b = b * c := by
    rw [mul_assoc, ← (hb.central.comm c).eq, ← mul_assoc, hb.idempotent.eq]
  have hcc : (b * c) * c = b * c := by rw [mul_assoc, hc.idempotent.eq]
  exact ((hb.eq_zero_or_eq_self _ hi hz hbb).resolve_left hne).symm.trans
    ((hc.eq_zero_or_eq_self _ hi hz hcc).resolve_left hne)

variable {K G V : Type u} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

/-- Two blocks cannot both act as identity on a nonzero module. -/
theorem eq_of_supports [Nontrivial V] (b c : Block K G)
    (ρ : Representation K G V) (hb : Supports b ρ) (hc : Supports c ρ) : b = c := by
  apply Subtype.ext
  apply primitive_eq_of_mul_ne_zero b.property c.property
  intro he
  letI : Nontrivial ρ.asModule := ρ.asModuleEquiv.symm.injective.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.asModule)
  have h : (b.val * c.val) • v = v := by rw [mul_smul, hc, hb]
  rw [he, zero_smul] at h
  exact hv h.symm

variable [Finite G] [FiniteDimensional K V]

/-- The same uniqueness follows for the actual JH support predicate. -/
theorem eq_of_jhSupported [Nontrivial V] (b c : Block K G)
    (ρ : Representation K G V) (hb : JHSupported b ρ) (hc : JHSupported c ρ) : b = c :=
  eq_of_supports b c ρ ((supports_iff_jhSupported b ρ).mpr hb)
    ((supports_iff_jhSupported c ρ).mpr hc)

end Feit.ModularBlocks
