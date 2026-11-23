import Feit.OddOrthogonalThirdTorusR34

/-! Native consequences of the exact published spinor/block dictionary.
The kernel, diagonal supplement and square intersection are constructed
from theta(block g)=[det g], not accepted as manuscript conclusions. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalSpinorTorusR34
open Matrix OddOrthogonalThirdTorusR34
open scoped MatrixGroups

variable {k D : Type*} [Field k] [Finite k] [Group D]

abbrev SquareClasses (k : Type*) [Field k] := kˣ ⧸ (powMonoidHom (α := kˣ) 2).range

def torus (block : GL (Fin 3) k →* D) : Subgroup D := (block.comp third).range

variable (block : GL (Fin 3) k →* D) (theta : D →* SquareClasses k)
  (hspin : ∀ g, theta (block g) =
    QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))

include hspin
theorem theta_third (a : kˣ) : theta (block (third a)) =
    QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a := by
  rw [hspin, third_det]

theorem special_le_kernel : (block.comp SpecialLinearGroup.toGL).range ≤ theta.ker := by
  rintro x ⟨M, rfl⟩
  change theta (block (SpecialLinearGroup.toGL M)) = 1
  rw [hspin]
  have hd : GeneralLinearGroup.det (SpecialLinearGroup.toGL M) = 1 := by
    apply Units.ext
    exact M.property
  rw [hd, map_one]

/-- The original spinor map is onto because the third-pair torus realizes every class. -/
theorem spinor_surjective : Function.Surjective theta := by
  intro q
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α := kˣ) 2).range q
  exact ⟨block (third a), (theta_third block theta hspin a).trans ha⟩

theorem kernel_torus_cover : theta.ker ⊔ torus block = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α := kˣ) 2).range (theta x)
  have ht : theta (block (third a)) = theta x := (theta_third block theta hspin a).trans ha
  have hm : x * (block (third a))⁻¹ ∈ theta.ker := by
    change theta (x * (block (third a))⁻¹) = 1
    rw [map_mul, map_inv, ht, mul_inv_cancel]
  have he : x = (x * (block (third a))⁻¹) * block (third a) := by simp
  rw [he]
  exact Subgroup.mul_mem_sup hm ⟨a, rfl⟩

/-- The literal torus intersection is its square image. -/
theorem kernel_torus_intersection :
    torus block ⊓ theta.ker = (powMonoidHom (α := kˣ) 2).range.map (block.comp third) := by
  apply le_antisymm
  · rintro x ⟨⟨a, rfl⟩, hx⟩
    change theta (block (third a)) = 1 at hx
    rw [theta_third block theta hspin] at hx
    exact ⟨a, (QuotientGroup.eq_one_iff a).mp hx, rfl⟩
  · rintro x ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    change theta (block (third a)) = 1
    rw [theta_third block theta hspin]
    exact (QuotientGroup.eq_one_iff a).mpr ha

omit hspin
theorem special_torus_disjoint (hblock : Function.Injective block) :
    (block.comp SpecialLinearGroup.toGL).range ⊓ torus block = ⊥ := by
  apply bot_unique
  rintro x ⟨⟨M, rfl⟩, a, ha⟩
  have he : third a = SpecialLinearGroup.toGL M := hblock ha
  have hzero : SpecialLinearGroup.toGL M ∈ (⊥ : Subgroup (GL (Fin 3) k)) :=
    OddOrthogonalThirdTorusR34.special_torus_disjoint.le ⟨⟨M, rfl⟩, a, he⟩
  apply Subgroup.mem_bot.mpr
  change block (SpecialLinearGroup.toGL M) = 1
  rw [Subgroup.mem_bot.mp hzero, map_one]

theorem torus_abelian : ∀ a b : torus block, a * b = b * a := by
  intro a b
  obtain ⟨s, hs⟩ := a.property
  obtain ⟨t, ht⟩ := b.property
  apply Subtype.ext
  change (a : D) * (b : D) = (b : D) * (a : D)
  rw [← hs, ← ht, ← map_mul, ← map_mul, mul_comm s t]

theorem torus_field_stable (phi : MulAut D) (sigma : k ≃+* k)
    (he : ∀ M, phi (block M) = block (GeneralLinearGroup.map sigma.toRingHom M)) :
    (torus block).map phi.toMonoidHom = torus block := by
  let sigmaU : kˣ ≃* kˣ := Units.mapEquiv sigma.toMulEquiv
  have ht (a : kˣ) : phi ((block.comp third) a) = (block.comp third) (sigmaU a) := by
    change phi (block (third a)) = block (third (sigmaU a))
    rw [he, third_map]
    rfl
  apply le_antisymm
  · rintro x ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨sigmaU a, (ht a).symm⟩
  · rintro x ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := sigmaU.surjective b
    exact ⟨(block.comp third) a, ⟨a, rfl⟩, ht a⟩

end Feit.OddOrthogonalSpinorTorusR34
