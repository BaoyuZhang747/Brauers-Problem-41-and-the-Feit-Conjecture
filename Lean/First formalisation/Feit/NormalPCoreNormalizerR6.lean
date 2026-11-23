import Feit.NormalPCoreR6

/-! Characteristic p-core images and literal ambient normalizers. -/

noncomputable section
namespace Feit.NormalPCoreNormalizerR6

open NormalPCoreR6

variable (p : ℕ) {G H : Type*} [Group G] [Group H]

theorem normalizer_le_pCoreNormalizer (P : Subgroup G) :
    Subgroup.normalizer P ≤ Subgroup.normalizer (↑((pCore p P).map P.subtype) : Set G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg u hu
  obtain ⟨a, ha, rfl⟩ := hu
  have he : P.map (MulAut.conj g).toMonoidHom = P :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  let e : P ≃* P := ((MulAut.conj g).subgroupMap P).trans (MulEquiv.subgroupCongr he)
  have hcore : e a ∈ pCore p P :=
    (Subgroup.characteristic_iff_le_comap.mp (inferInstance : (pCore p P).Characteristic) e) ha
  exact ⟨e a, hcore, rfl⟩

theorem pCore_range_image (f : G →* H) (hf : Function.Injective f) :
    (pCore p f.range).map f.range.subtype = (pCore p G).map f := by
  have hinj : Function.Injective f.rangeRestrict := MonoidHom.rangeRestrict_injective_iff.mpr hf
  have hcore := pCore_map_surjective_of_ker_isPGroup p f.rangeRestrict
    f.rangeRestrict_surjective (IsPGroup.ker_isPGroup_of_injective hinj)
  rw [← hcore, Subgroup.map_map]
  rfl

end Feit.NormalPCoreNormalizerR6
