import Feit.RegularSubgroupKernelR8
import Feit.TwoStepBinaryNormalFormR8

/-! A genuine regular extension retains its full left kernel. The field
kernel inside B0 is derived from the preferred-right graph kernel and the
proved regular intersection. No relation between full lifts is assumed. -/
noncomputable section
namespace Feit.RegularFieldKernelR8
variable {G E Q H : Type*} [Group G] [Group E] [Group Q] [Group H]
  (j : G→*E) (L : Subgroup G) (B0 : Subgroup E)
  (right : E→*Q) (field : Q→*H) (t : E)
  (hreg : right.ker=j.range)
  (hB : B0⊓j.range=L.map j) (ht : t∈B0)
  (hfield : field.ker=Subgroup.zpowers (right t))

include hreg hB ht hfield in
theorem field_kernel : B0⊓(field.comp right).ker=L.map j⊔Subgroup.zpowers t := by
  have hLB : L.map j≤B0 := hB ▸ inf_le_left
  apply le_antisymm
  · rintro x ⟨hx,hxfield⟩
    have hr : right x∈Subgroup.zpowers (right t) := by
      rw [←hfield]
      exact hxfield
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hr
    have hz : right (x*(t^i)⁻¹)=1 := by
      rw [map_mul,map_inv,map_zpow,hi,mul_inv_cancel]
    have hu : x*(t^i)⁻¹∈L.map j := by
      apply hB.le
      refine ⟨B0.mul_mem hx (B0.inv_mem (B0.zpow_mem ht i)),?_⟩
      rw [←hreg]
      exact hz
    have he : x=(x*(t^i)⁻¹)*t^i := by group
    rw [he]
    exact (L.map j⊔Subgroup.zpowers t).mul_mem (Subgroup.mem_sup_left hu)
      (Subgroup.mem_sup_right ((Subgroup.zpowers t).zpow_mem (Subgroup.mem_zpowers t) i))
  · apply sup_le
    · intro x hx
      refine ⟨hLB hx,?_⟩
      have hr : right x=1 := by
        change x∈right.ker
        rw [hreg]
        exact (Subgroup.map_le_range j L) hx
      change field (right x)=1
      rw [hr,map_one]
    · apply Subgroup.zpowers_le.mpr
      refine ⟨ht,?_⟩
      change right t∈field.ker
      rw [hfield]
      exact Subgroup.mem_zpowers _

include hreg hB ht in
theorem graph_square (hpower : (right t)^2=1) : t^2∈L.map j := by
  apply hB.le
  refine ⟨B0.pow_mem ht 2,?_⟩
  rw [←hreg]
  change right (t^2)=1
  rw [map_pow,hpower]

include hreg hB ht hfield in
theorem normalizes_field_kernel (x : E) (hx : x∈B0) :
    x∈Subgroup.normalizer ((L.map j⊔Subgroup.zpowers t : Subgroup E):Set E) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [←field_kernel j L B0 right field t hreg hB ht hfield]
  let pi := field.comp right
  change (y∈B0 ∧ pi y=1) ↔ (x*y*x⁻¹∈B0 ∧ pi (x*y*x⁻¹)=1)
  constructor
  · rintro ⟨hy,hp⟩
    refine ⟨B0.mul_mem (B0.mul_mem hx hy) (B0.inv_mem hx),?_⟩
    rw [map_mul,map_mul,map_inv,hp,mul_one,mul_inv_cancel]
  · rintro ⟨hy,hp⟩
    have he : x⁻¹*(x*y*x⁻¹)*x=y := by group
    refine ⟨?_,?_⟩
    · exact he ▸ B0.mul_mem (B0.mul_mem (B0.inv_mem hx) hy) hx
    · rw [←he,map_mul,map_mul,map_inv,hp,mul_one,inv_mul_cancel]

end Feit.RegularFieldKernelR8
