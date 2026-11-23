import Feit.RegularSemilinearCoverR8

/-! Exact kernel/intersection calculation for a genuine regular extension.
The corrected-word subgroup is kept separately from the whole regular Levi:
only the former is required to meet the regular group inside that Levi. -/
noncomputable section
open scoped Pointwise
namespace Feit.RegularSubgroupKernelR8
variable {G E Q : Type*} [Group G] [Group E] [Group Q]
  (j : G→*E) (L : Subgroup G) (K : Subgroup E)
  (hKL : K≤Subgroup.normalizer (L.map j : Set E))
  (hKreg : K⊓j.range≤L.map j)

include hKL in
theorem factor (x : ↥(L.map j⊔K)) :
    ∃l : L,∃k : K,x.val=j l.val*k.val := by
  have hx : x.val∈L.map j⊔K := x.property
  rw [←SetLike.mem_coe,Subgroup.coe_mul_of_right_le_normalizer_left _ _ hKL] at hx
  obtain ⟨u,⟨l,hl,rfl⟩,k,hk,he⟩ := hx
  exact ⟨⟨l,hl⟩,⟨k,hk⟩,he.symm⟩

include hKL hKreg in
theorem regular_intersection : (L.map j⊔K)⊓j.range=L.map j := by
  apply le_antisymm
  · intro x hx
    obtain ⟨l,k,hxk⟩ := factor j L K hKL ⟨x,hx.1⟩
    change x=j l.val*k.val at hxk
    have hkreg : k.val∈j.range := by
      have h := j.range.mul_mem (j.range.inv_mem ⟨l.val,rfl⟩) hx.2
      rw [hxk,inv_mul_cancel_left] at h
      exact h
    rw [hxk]
    exact (L.map j).mul_mem ⟨l.val,l.property,rfl⟩ (hKreg ⟨k.property,hkreg⟩)
  · exact le_inf le_sup_left (Subgroup.map_le_range _ _)

include hKL hKreg in
theorem regular_preimage (hj : Function.Injective j) : (L.map j⊔K).comap j=L := by
  ext g
  constructor
  · intro hg
    have h : j g∈L.map j := (regular_intersection j L K hKL hKreg).le ⟨hg,⟨g,rfl⟩⟩
    obtain ⟨l,hl,he⟩ := h
    exact hj he ▸ hl
  · intro hg
    exact Subgroup.mem_sup_left ⟨g,hg,rfl⟩

include hKL hKreg in
theorem restricted_kernel (pi : E→*Q) (hpi : pi.ker=j.range) :
    (pi.comp (L.map j⊔K).subtype).ker=(L.map j).subgroupOf (L.map j⊔K) := by
  ext x
  change pi x.val=1 ↔x.val∈L.map j
  change x.val∈pi.ker ↔x.val∈L.map j
  rw [hpi]
  constructor
  · intro hx
    exact (regular_intersection j L K hKL hKreg).le ⟨x.property,hx⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨g,he⟩

theorem regular_projected_one (pi : E→*Q) (hpi : pi.ker=j.range) (g : G) :
    pi (j g)=1 := by
  change j g∈pi.ker
  rw [hpi]
  exact ⟨g,rfl⟩

include hKL in
theorem restricted_range (pi : E→*Q) (hpi : pi.ker=j.range) :
    (pi.comp (L.map j⊔K).subtype).range=K.map pi := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨l,k,hx⟩ := factor j L K hKL x
    change pi x.val∈K.map pi
    rw [hx,map_mul,regular_projected_one j pi hpi,one_mul]
    exact ⟨k.val,k.property,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k,Subgroup.mem_sup_right hk⟩,rfl⟩

end Feit.RegularSubgroupKernelR8
