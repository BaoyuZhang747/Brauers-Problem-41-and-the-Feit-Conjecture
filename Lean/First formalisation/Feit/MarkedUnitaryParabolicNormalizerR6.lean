import Feit.MarkedUnitaryPCoreR6
import Feit.MarkedUnitaryRadicalNormalizerR6
import Feit.NormalPCoreNormalizerR6

/-! Actual GU normalizers of the marked parabolic and its determinant-one
intersection. The whole GU center is contained in the parabolic. -/

noncomputable section
namespace Feit.MarkedUnitaryParabolicNormalizerR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryParabolicProjectionR6 MarkedUnitarySpecialProjectionR6
open MarkedUnitaryRadicalNormalizerR6 MarkedUnitaryPCoreR6 NormalPCoreR6 NormalPCoreNormalizerR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

theorem whole_center_le (hl : 0 < l) :
    Subgroup.center (hyperbolicGU F K hquad l v) ≤ parabolicInGU F K hquad l v := by
  rw [← radicalInGU_normalizer F K hquad l v hl]
  exact Subgroup.center_le_normalizer _

def specialInclusion : parabolicSpecial F K hquad l v →* ambient K l v :=
  (MarkedUnitaryFlagR6.parabolic F K hquad l v).subtype.comp
    (parabolicSpecial F K hquad l v).subtype

def specialParabolicImage : Subgroup (ambient K l v) := (specialInclusion F K hquad l v).range

theorem specialInclusion_injective : Function.Injective (specialInclusion F K hquad l v) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem mem_specialParabolicImage (g : ambient K l v) :
    g ∈ specialParabolicImage F K hquad l v ↔
      g ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v ∧ g.val.det = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val.property,(mem_parabolicSpecial_iff F K hquad l v u.val).mp u.property⟩
  · rintro ⟨hp, hd⟩
    exact ⟨⟨⟨g,hp⟩,(mem_parabolicSpecial_iff F K hquad l v ⟨g,hp⟩).mpr hd⟩,rfl⟩

theorem parabolic_le_specialImageNormalizer :
    MarkedUnitaryFlagR6.parabolic F K hquad l v ≤
      Subgroup.normalizer (specialParabolicImage F K hquad l v) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg u hu
  obtain ⟨huP, huD⟩ := (mem_specialParabolicImage F K hquad l v u).mp hu
  apply (mem_specialParabolicImage F K hquad l v _).mpr
  refine ⟨(MarkedUnitaryFlagR6.parabolic F K hquad l v).mul_mem
    ((MarkedUnitaryFlagR6.parabolic F K hquad l v).mul_mem hg huP)
    ((MarkedUnitaryFlagR6.parabolic F K hquad l v).inv_mem hg), ?_⟩
  change (g.val * u.val * g.inv).det = 1
  rw [Matrix.det_mul, Matrix.det_mul, huD, mul_one, ← Matrix.det_mul, g.val_inv, Matrix.det_one]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem specialImage_pCore_image :
    (pCore p (specialParabolicImage F K hquad l v)).map
      (specialParabolicImage F K hquad l v).subtype = unipotentRadical F K hquad l v := by
  rw [specialParabolicImage, pCore_range_image p _ (specialInclusion_injective F K hquad l v)]
  change (pCore p (parabolicSpecial F K hquad l v)).map
    ((MarkedUnitaryFlagR6.parabolic F K hquad l v).subtype.comp
      (parabolicSpecial F K hquad l v).subtype) = _
  rw [← Subgroup.map_map, parabolicSpecial_pCore_image]
  rfl

include p in
theorem parabolic_ambient_normalizer_inter (hl : 0 < l) :
    Subgroup.normalizer (MarkedUnitaryFlagR6.parabolic F K hquad l v) ⊓
      hyperbolicGU F K hquad l v = MarkedUnitaryFlagR6.parabolic F K hquad l v := by
  apply le_antisymm
  · have h := normalizer_le_pCoreNormalizer p (MarkedUnitaryFlagR6.parabolic F K hquad l v)
    rw [parabolic_pCore_image] at h
    calc
      Subgroup.normalizer (MarkedUnitaryFlagR6.parabolic F K hquad l v) ⊓
          hyperbolicGU F K hquad l v ≤
          Subgroup.normalizer (unipotentRadical F K hquad l v) ⊓ hyperbolicGU F K hquad l v :=
        inf_le_inf_right _ h
      _ = _ := ambient_normalizer_inter F K hquad l v hl
  · exact le_inf (MarkedUnitaryFlagR6.parabolic F K hquad l v).le_normalizer inf_le_right

include p in
theorem parabolicInGU_self_normalizing (hl : 0 < l) :
    Subgroup.normalizer (parabolicInGU F K hquad l v) = parabolicInGU F K hquad l v := by
  have hr : MarkedUnitaryFlagR6.parabolic F K hquad l v ≤
      (hyperbolicGU F K hquad l v).subtype.range := by
    rw [Subgroup.range_subtype]
    exact inf_le_right
  change Subgroup.normalizer (↑((MarkedUnitaryFlagR6.parabolic F K hquad l v).comap
    (hyperbolicGU F K hquad l v).subtype) : Set (hyperbolicGU F K hquad l v)) = _
  rw [← Subgroup.comap_normalizer_eq_of_le_range hr]
  ext g
  change g.val ∈ Subgroup.normalizer (MarkedUnitaryFlagR6.parabolic F K hquad l v) ↔
    g.val ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v
  have he := congrArg (fun H : Subgroup (ambient K l v) => g.val ∈ H)
    (parabolic_ambient_normalizer_inter F K hquad l v p hl)
  simpa [parabolicInGU, g.property] using he

include p in
theorem specialImage_ambient_normalizer_inter (hl : 0 < l) :
    Subgroup.normalizer (specialParabolicImage F K hquad l v) ⊓ hyperbolicGU F K hquad l v =
      MarkedUnitaryFlagR6.parabolic F K hquad l v := by
  apply le_antisymm
  · have h := normalizer_le_pCoreNormalizer p (specialParabolicImage F K hquad l v)
    rw [specialImage_pCore_image] at h
    calc
      Subgroup.normalizer (specialParabolicImage F K hquad l v) ⊓ hyperbolicGU F K hquad l v ≤
          Subgroup.normalizer (unipotentRadical F K hquad l v) ⊓ hyperbolicGU F K hquad l v :=
        inf_le_inf_right _ h
      _ = _ := ambient_normalizer_inter F K hquad l v hl
  · exact le_inf (parabolic_le_specialImageNormalizer F K hquad l v) inf_le_right

end Feit.MarkedUnitaryParabolicNormalizerR6
