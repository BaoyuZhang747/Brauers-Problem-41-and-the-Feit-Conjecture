import Feit.TwoStepWordExtensionR7

/-! The actual preimage of a join when the mapped subgroup normalizes the
other factor. The proof retains its M-times-K factorization. -/
noncomputable section
open scoped Pointwise
namespace Feit.SubgroupMappedJoinPreimageR7
variable {G H : Type*} [Group G] [Group H]

theorem comap_join_map (f : H→*G) (M : Subgroup G) (K : Subgroup H)
    (hK : K.map f≤Subgroup.normalizer (M : Set G)) :
    (M⊔K.map f).comap f=M.comap f⊔K := by
  apply le_antisymm
  · intro x hx
    change f x∈M⊔K.map f at hx
    rw [←SetLike.mem_coe,Subgroup.coe_mul_of_right_le_normalizer_left M (K.map f) hK] at hx
    obtain ⟨m,hm,k,hk,he⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hk
    change m∈M at hm
    have hd : x*v⁻¹∈M.comap f := by
      change f (x*v⁻¹)∈M
      rw [map_mul,map_inv,←he]
      simpa only [mul_assoc,mul_inv_cancel,mul_one] using hm
    have hp := (M.comap f⊔K).mul_mem (Subgroup.mem_sup_left hd) (Subgroup.mem_sup_right hv)
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using hp
  · refine sup_le ?_ ?_
    · intro x hx
      exact Subgroup.mem_sup_left hx
    · intro x hx
      exact Subgroup.mem_sup_right ⟨x,hx,rfl⟩

end Feit.SubgroupMappedJoinPreimageR7
