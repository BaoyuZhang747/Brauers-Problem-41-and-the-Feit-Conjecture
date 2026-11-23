import Feit.MarkedLinearPCoreR6
import Feit.NormalPCoreNormalizerR6

/-! The marked GL and SL parabolics are self-normalizing; the actual SL
parabolic has ambient GL normalizer the original flag parabolic.  The proof
uses the computed p-core, not an assumed parabolic normalizer theorem. -/

noncomputable section
namespace Feit.MarkedLinearParabolicNormalizerR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearRadicalNormalizerR6
open MarkedLinearPCoreR6 NormalPCoreR6 NormalPCoreNormalizerR6

variable (K : Type*) [Field K] (l v : ℕ)

def specialInclusion : specialParabolic K l v →* ambient K l v :=
  Matrix.SpecialLinearGroup.toGL.comp (specialParabolic K l v).subtype

def specialParabolicImage : Subgroup (ambient K l v) := (specialInclusion K l v).range

theorem specialInclusion_injective : Function.Injective (specialInclusion K l v) :=
  Matrix.SpecialLinearGroup.toGL_injective.comp Subtype.val_injective

theorem mem_specialParabolicImage (g : ambient K l v) :
    g ∈ specialParabolicImage K l v ↔
      g ∈ parabolic K l v ∧ Matrix.GeneralLinearGroup.det g = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.property, GeneralLinearDeterminantQuotientR3.determinant_toGL K (Index l v) s.val⟩
  · rintro ⟨hg, hd⟩
    let s : Matrix.SpecialLinearGroup (Index l v) K := ⟨g.val, congrArg Units.val hd⟩
    have hs : Matrix.SpecialLinearGroup.toGL s = g := Units.ext rfl
    have hsp : s ∈ specialParabolic K l v := by
      change Matrix.SpecialLinearGroup.toGL s ∈ parabolic K l v
      rw [hs]
      exact hg
    exact ⟨⟨s, hsp⟩, hs⟩

theorem specialParabolicImage_eq_inter : specialParabolicImage K l v =
    parabolic K l v ⊓ GeneralLinearDeterminantQuotientR3.specialImage K (Index l v) := by
  ext g
  rw [mem_specialParabolicImage, Subgroup.mem_inf,
    ← GeneralLinearDeterminantQuotientR3.determinant_ker, MonoidHom.mem_ker]

theorem parabolic_le_specialImageNormalizer :
    parabolic K l v ≤ Subgroup.normalizer (specialParabolicImage K l v) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg u hu
  obtain ⟨huP, huD⟩ := (mem_specialParabolicImage K l v u).mp hu
  apply (mem_specialParabolicImage K l v _).mpr
  refine ⟨(parabolic K l v).mul_mem ((parabolic K l v).mul_mem hg huP)
    ((parabolic K l v).inv_mem hg), ?_⟩
  simp only [map_mul, map_inv, huD, mul_one, mul_inv_cancel]

variable [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem specialImage_pCore_image :
    (pCore p (specialParabolicImage K l v)).map (specialParabolicImage K l v).subtype =
      unipotentRadical K l v := by
  rw [specialParabolicImage, pCore_range_image p _ (specialInclusion_injective K l v)]
  change (pCore p (specialParabolic K l v)).map
    (Matrix.SpecialLinearGroup.toGL.comp (specialParabolic K l v).subtype) = _
  rw [← Subgroup.map_map, specialParabolic_pCore_image]
  exact Subgroup.map_comap_eq_self (unipotentRadical_le_specialImage K l v)

include p in
theorem parabolic_self_normalizing (hl : 0 < l) :
    Subgroup.normalizer (parabolic K l v) = parabolic K l v := by
  apply le_antisymm _ (parabolic K l v).le_normalizer
  have h := normalizer_le_pCoreNormalizer p (parabolic K l v)
  rw [parabolic_pCore_image, radicalNormalizer_eq_parabolic K l v hl] at h
  exact h

include p in
theorem specialParabolic_self_normalizing (hl : 0 < l) :
    Subgroup.normalizer (specialParabolic K l v) = specialParabolic K l v := by
  apply le_antisymm _ (specialParabolic K l v).le_normalizer
  have h := normalizer_le_pCoreNormalizer p (specialParabolic K l v)
  rw [specialParabolic_pCore_image, specialRadical_normalizer K l v hl] at h
  exact h

include p in
theorem specialParabolic_ambient_normalizer (hl : 0 < l) :
    Subgroup.normalizer (specialParabolicImage K l v) = parabolic K l v := by
  apply le_antisymm _ (parabolic_le_specialImageNormalizer K l v)
  have h := normalizer_le_pCoreNormalizer p (specialParabolicImage K l v)
  rw [specialImage_pCore_image, radicalNormalizer_eq_parabolic K l v hl] at h
  exact h

end Feit.MarkedLinearParabolicNormalizerR6
