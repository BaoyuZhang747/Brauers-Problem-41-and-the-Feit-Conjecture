import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center

/-! The current mixed E7 proof uses the sixth torus coordinate, rather
than coprimality with the order of Z(E6). The centre generator has a
primitive third root in this coordinate; the selected SL3*SL2 torus has
coordinate one. These precise root-datum inputs force actual separation,
even when 3 divides B. The image then misses the SAME centralizing Tdelta. -/
noncomputable section
namespace Feit.E7MixedOriginalCentralSeparationR49

variable {G R X : Type*} [Group G] [Group R] [Group X]

theorem original_center_disjoint
    (T K : Subgroup G) (z : T) (sixth : T →* R)
    (horder : orderOf (sixth z)=3)
    (hcenter : ∀ x : G, x∈Subgroup.center G → ∃ n : Fin 3, x=(z.val)^n.val)
    (hsmall : ∀ x : T, x.val∈K → sixth x=1) :
    Disjoint K (Subgroup.center G) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx hxZ
  obtain ⟨n,rfl⟩ := hcenter x hxZ
  have he := hsmall (z^n.val) hx
  rw [map_pow] at he
  have hn : n.val=0 := by
    by_contra hn
    exact (pow_ne_one_of_lt_orderOf hn
      (by rw [horder];exact n.isLt)) he
  rw [hn,pow_zero]

theorem original_torus_disjoint
    (T K : Subgroup G) (z : T) (sixth : T →* R)
    (horder : orderOf (sixth z)=3)
    (hcenter : ∀ x : G, x∈Subgroup.center G → ∃ n : Fin 3, x=(z.val)^n.val)
    (hsmall : ∀ x : T, x.val∈K → sixth x=1)
    (iota : G →* X) (hinj : Function.Injective iota) (Delta : Subgroup X)
    (hcentral : ∀ t : Delta, ∀ g : G, Commute t.val (iota g)) :
    Disjoint (K.map iota) Delta := by
  have hd := original_center_disjoint T K z sixth horder hcenter hsmall
  apply Subgroup.disjoint_def.mpr
  intro x hx hxD
  obtain ⟨k,hk,rfl⟩ := hx
  have hkZ : k∈Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply hinj
    simpa only [map_mul] using (hcentral ⟨iota k,hxD⟩ g).eq.symm
  have hk1 : k=1 := Subgroup.disjoint_def.mp hd hk hkZ
  rw [hk1,map_one]

#check original_center_disjoint
#check original_torus_disjoint
end Feit.E7MixedOriginalCentralSeparationR49
