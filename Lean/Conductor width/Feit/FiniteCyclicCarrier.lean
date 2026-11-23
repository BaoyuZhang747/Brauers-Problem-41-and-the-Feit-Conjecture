import Feit.CyclicQuotientActionExtension

/-! Actual cyclic carriers for fin:cyclic-general. The subgroup Z is normal,
and its given line is invariant under h; Z need not be central in Z<h>.
No splitting, extension character, or intersection conclusion is assumed. -/

noncomputable section
namespace Feit.FiniteCyclicCarrier

variable {E L : Type*} [Group E] [CommGroup L]
variable (Z : Subgroup E) [Z.Normal] (h : E)

def carrier : Subgroup E := Z ⊔ Subgroup.zpowers h

theorem le_carrier : Z ≤ carrier Z h := le_sup_left

theorem generator_mem : h ∈ carrier Z h :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers h)

def generator : carrier Z h := ⟨h, generator_mem Z h⟩

theorem exists_zpow (x : carrier Z h) : ∃ z : Z, ∃ n : ℤ, (z : E) * h ^ n = x := by
  obtain ⟨z, hz, t, ht, he⟩ := Subgroup.mem_sup_of_normal_left.mp x.property
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  exact ⟨⟨z, hz⟩, n, he⟩

theorem quotient_generator :
    Subgroup.zpowers (QuotientGroup.mk' (Z.subgroupOf (carrier Z h)) (generator Z h)) = ⊤ := by
  apply top_unique
  intro q _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf (carrier Z h)) q
  obtain ⟨z, n, he⟩ := exists_zpow Z h x
  let zH : carrier Z h := ⟨z, le_carrier Z h z.property⟩
  have heH : zH * generator Z h ^ n = x := Subtype.ext he
  have hz : QuotientGroup.mk' (Z.subgroupOf (carrier Z h)) zH = 1 :=
    (QuotientGroup.eq_one_iff _).mpr z.property
  refine ⟨n, ?_⟩
  have hq := congrArg (QuotientGroup.mk' (Z.subgroupOf (carrier Z h))) heH
  simpa only [map_mul, map_zpow, hz, one_mul] using hq

def subgroupLine (ν : Z →* L) : Z.subgroupOf (carrier Z h) →* L :=
  ν.comp (Subgroup.subgroupOfEquivOfLe (le_carrier Z h)).toMonoidHom

variable (ν : Z →* L) (c : L)
  (hinv : ∀ z : Z, ν (conjugationAction Z h z) = ν z)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Z, c ^ j = ν ⟨h ^ j, hj⟩)

include hinv in
theorem line_conjugation :
    (subgroupLine Z h ν).comp (conjugationAction (Z.subgroupOf (carrier Z h))
      (generator Z h)).toMonoidHom =
      (MulAut.conj c).toMonoidHom.comp (subgroupLine Z h ν) := by
  apply MonoidHom.ext
  intro z
  change ν (conjugationAction Z h ⟨z.val.val, z.property⟩) =
    c * ν ⟨z.val.val, z.property⟩ * c⁻¹
  rw [hinv]
  simp [mul_comm, mul_left_comm]

include hpower in
theorem line_power :
    c ^ orderOf (QuotientGroup.mk' (Z.subgroupOf (carrier Z h)) (generator Z h)) =
      subgroupLine Z h ν (CyclicQuotientActionExtension.powerElement
        (Z.subgroupOf (carrier Z h)) (generator Z h)) := by
  exact hpower _ (CyclicQuotientActionExtension.powerElement
    (Z.subgroupOf (carrier Z h)) (generator Z h)).property

/-- The source formula defines a genuine linear character on Z<h>. -/
def line : carrier Z h →* L :=
  CyclicQuotientActionExtension.extend (Z.subgroupOf (carrier Z h)) (generator Z h)
    (subgroupLine Z h ν) c (line_conjugation Z h ν c hinv)
    (quotient_generator Z h) (line_power Z h ν c hpower)

@[simp] theorem line_generator : line Z h ν c hinv hpower (generator Z h) = c :=
  CyclicQuotientActionExtension.extend_generator _ _ _ _ _ _ _

@[simp] theorem line_subgroup (z : Z) :
    line Z h ν c hinv hpower (Subgroup.inclusion (le_carrier Z h) z) = ν z :=
  CyclicQuotientActionExtension.extend_subgroup _ _ _ _ _ _ _
    ((Subgroup.subgroupOfEquivOfLe (le_carrier Z h)).symm z)

theorem line_zpow (z : Z) (n : ℤ) :
    line Z h ν c hinv hpower
      (Subgroup.inclusion (le_carrier Z h) z * generator Z h ^ n) = ν z * c ^ n := by
  rw [map_mul, map_zpow, line_subgroup, line_generator]

include hinv hpower in
theorem existsUnique_line : ∃! Y : carrier Z h →* L,
    Y.comp (Subgroup.inclusion (le_carrier Z h)) = ν ∧ Y (generator Z h) = c := by
  refine ⟨line Z h ν c hinv hpower, ⟨?_, line_generator Z h ν c hinv hpower⟩, ?_⟩
  · apply MonoidHom.ext
    exact line_subgroup Z h ν c hinv hpower
  · intro Y hY
    apply CyclicQuotientActionExtension.hom_ext (Z.subgroupOf (carrier Z h))
      (generator Z h) (quotient_generator Z h)
    · apply MonoidHom.ext
      intro z
      have hz := DFunLike.congr_fun hY.1 (Subgroup.subgroupOfEquivOfLe (le_carrier Z h) z)
      exact hz.trans (line_subgroup Z h ν c hinv hpower
        (Subgroup.subgroupOfEquivOfLe (le_carrier Z h) z)).symm
    · exact hY.2.trans (line_generator Z h ν c hinv hpower).symm

variable (T : Subgroup E) [T.Normal]

/-- The source intersection is the literal Z<h^b>, with b the quotient order. -/
theorem intersection (hZT : Z ≤ T) :
    carrier Z h ⊓ T = carrier Z (h ^ orderOf (QuotientGroup.mk' T h)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z, n, he⟩ := exists_zpow Z h ⟨x, hx.1⟩
    have hq : QuotientGroup.mk' T h ^ n = 1 := by
      have hq := congrArg (QuotientGroup.mk' T) he
      have hz : QuotientGroup.mk' T (z : E) = 1 := (QuotientGroup.eq_one_iff _).mpr (hZT z.property)
      have hxT : QuotientGroup.mk' T x = 1 := (QuotientGroup.eq_one_iff _).mpr hx.2
      simpa only [map_mul, map_zpow, hz, one_mul, hxT] using hq
    obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hq
    change (z : E) * h ^ n = x at he
    rw [← he, hk, zpow_mul, zpow_natCast]
    exact Subgroup.mul_mem_sup z.property (Subgroup.zpow_mem_zpowers _ _)
  · apply sup_le
    · exact le_inf (le_carrier Z h) hZT
    · apply Subgroup.zpowers_le.mpr
      refine ⟨(carrier Z h).pow_mem (generator_mem Z h) _, ?_⟩
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' T (h ^ orderOf (QuotientGroup.mk' T h)) = 1
      rw [map_pow, pow_orderOf_eq_one]

theorem ambient_cover (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤) :
    T ⊔ carrier Z h = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := CyclicQuotientActionExtension.toAmbient_surjective T h hgen x
  exact Subgroup.mul_mem_sup y.left.property
    (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers h (Multiplicative.toAdd y.right)))

end Feit.FiniteCyclicCarrier
