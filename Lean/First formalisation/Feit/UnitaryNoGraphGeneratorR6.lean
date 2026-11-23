import Feit.UnitaryNoGraphOrderR6

/-! The genuine generator phi^(k(r+1)) of a unitary finite outer-word subgroup
without its pure graph element, including r=1 and k=f. -/
noncomputable section
namespace Feit.UnitaryNoGraphGeneratorR6
open Subgroup UnitaryNoGraphOrderR6 CyclicSubgroupCanonicalGeneratorR6

theorem generator_mem_order (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    field f^((f/Nat.card E)*(Nat.card E+1))∈E ∧
      orderOf (field f^((f/Nat.card E)*(Nat.card E+1)))=Nat.card E := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  have hd := subgroup_card_dvd f hf E hno
  have hr := subgroup_card_odd f hf E hno
  have hh : 2*((Nat.card E+1)/2)=Nat.card E+1 := by
    obtain ⟨s,hs⟩ := hr
    omega
  have hp : orderOf (field f)=Nat.card (Outer f) := by
    change orderOf (field f)=Nat.card (ZMod (2*f))
    rw [Nat.card_zmod,field_order]
  have hm := canonical_generator_mem (Outer f) (field f) hp E
  have ho := canonical_generator_order (Outer f) (field f) hp E
  change field f^(Nat.card (ZMod (2*f))/Nat.card E)∈E at hm
  change orderOf (field f^(Nat.card (ZMod (2*f))/Nat.card E))=Nat.card E at ho
  rw [Nat.card_zmod,Nat.mul_div_assoc 2 hd] at hm ho
  have he : field f^((f/Nat.card E)*(Nat.card E+1))=
      (field f^(2*(f/Nat.card E)))^((Nat.card E+1)/2) := by
    rw [←pow_mul]
    congr 1
    calc
      (f/Nat.card E)*(Nat.card E+1) = (f/Nat.card E)*(2*((Nat.card E+1)/2)) := congrArg (fun t : ℕ => (f/Nat.card E)*t) hh.symm
      _ = (2*(f/Nat.card E))*((Nat.card E+1)/2) := by ac_rfl
  rw [he]
  refine ⟨E.pow_mem hm _,?_⟩
  have hc : Nat.Coprime (orderOf (field f^(2*(f/Nat.card E)))) ((Nat.card E+1)/2) := by
    rw [ho]
    exact (half_successor_coprime _ hr).symm
  rw [hc.orderOf_pow,ho]

theorem subgroup_eq_generator (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    E=zpowers (field f^((f/Nat.card E)*(Nat.card E+1))) := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  obtain ⟨hm,ho⟩ := generator_mem_order f hf E hno
  symm
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hm)
  rw [Nat.card_zpowers,ho]

theorem graph_field_restriction (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    graph f*field f^(f/Nat.card E)=field f^((f/Nat.card E)*(Nat.card E+1)) := by
  rw [graph,←pow_add,Nat.mul_add,Nat.mul_one,
    Nat.div_mul_cancel (subgroup_card_dvd f hf E hno)]

theorem graph_field_generates (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    E=zpowers (graph f*field f^(f/Nat.card E)) := by
  rw [graph_field_restriction f hf E hno]
  exact subgroup_eq_generator f hf E hno

end Feit.UnitaryNoGraphGeneratorR6