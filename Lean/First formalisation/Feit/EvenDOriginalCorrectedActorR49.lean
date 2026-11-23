import Feit.CyclicCharacterStabilizerR12

/-! The same rational D5 correction preserves the original inner-cyclic
image and character action. Its rational conjugator also preserves outer
faithfulness. These elementary consequences connect the corrected actor to
the original automorphism structure; they do not identify the original
Levi, construct its rational lift, or assert a full manuscript conclusion. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCorrectedActorR49
open SelectorStabilizerGeometryR2

variable {S : Type} [Group S]

theorem conjugate_inner (a : MulAut S) (n : S) :
    a * MulAut.conj n * a⁻¹ = MulAut.conj (a n) := by
  apply MulEquiv.ext
  intro x
  change a (n * a.symm x * n⁻¹) = a n * x * (a n)⁻¹
  rw [map_mul,map_mul,map_inv,a.apply_symm_apply]

theorem corrected_inner_cyclic_image (phi : MulAut S) (c : S) :
    (MulAut.conj : S →* MulAut S).range ⊔
      Subgroup.zpowers (MulAut.conj c * phi) =
    (MulAut.conj : S →* MulAut S).range ⊔ Subgroup.zpowers phi := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Subgroup.zpowers_le.mpr
    exact Subgroup.mul_mem_sup ⟨c,rfl⟩ (Subgroup.mem_zpowers phi)
  · apply sup_le le_sup_left
    apply Subgroup.zpowers_le.mpr
    have h := Subgroup.mul_mem_sup
      (show (MulAut.conj c)⁻¹ ∈ (MulAut.conj : S →* MulAut S).range from
        (MulAut.conj : S →* MulAut S).range.inv_mem ⟨c,rfl⟩)
      (Subgroup.mem_zpowers (MulAut.conj c * phi))
    simpa only [inv_mul_cancel_left] using h

theorem corrected_character_action (phi : MulAut S) (c : S) (chi : Irr S) :
    Irr.automorphism (MulAut.conj c * phi) chi = Irr.automorphism phi chi := by
  rw [Irr.automorphism_mul]
  exact inner_le_automorphisms (Irr.automorphism phi chi) ⟨c,rfl⟩

theorem corrected_outer_faithful (phi sigma : MulAut S) (u : S)
    (hc : MulAut.conj u * phi * (MulAut.conj u)⁻¹ = sigma)
    (houter : ∀ z : Subgroup.zpowers phi,
      z.val ∈ (MulAut.conj : S →* MulAut S).range → z=1) :
    ∀ z : Subgroup.zpowers sigma,
      z.val ∈ (MulAut.conj : S →* MulAut S).range → z=1 := by
  intro z hzinner
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp z.property
  obtain ⟨n,hn⟩ := hzinner
  have hpower : MulAut.conj u * phi^k * (MulAut.conj u)⁻¹ = sigma^k := by
    have h := map_zpow (MulAut.conj (MulAut.conj u)) phi k
    change MulAut.conj u * phi^k * (MulAut.conj u)⁻¹ =
      (MulAut.conj u * phi * (MulAut.conj u)⁻¹)^k at h
    simpa only [hc] using h
  have hphi : phi^k ∈ (MulAut.conj : S →* MulAut S).range := by
    refine ⟨(MulAut.conj u)⁻¹ n,?_⟩
    rw [←conjugate_inner ((MulAut.conj u)⁻¹) n]
    rw [inv_inv,hn,←hk,←hpower]
    group
  have htrivial := houter ⟨phi^k,Subgroup.zpow_mem_zpowers phi k⟩ hphi
  have he : phi^k=1 := congrArg Subtype.val htrivial
  apply Subtype.ext
  change z.val=1
  rw [←hk,←hpower,he]
  group

#check corrected_inner_cyclic_image
#check corrected_character_action
#check corrected_outer_faithful
end Feit.EvenDOriginalCorrectedActorR49
