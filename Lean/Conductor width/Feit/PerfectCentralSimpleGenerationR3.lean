import Feit.PerfectCentralExtension
import Mathlib.GroupTheory.Subgroup.Simple

/-! Generation from a conjugation-stable noncentral subset in a perfect
group with simple central quotient. Every subgroup operation is in the
original group; no generation or factorization conclusion is assumed. -/

namespace Feit.PerfectCentralSimpleGenerationR3
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem closure_normal_of_conjugation_stable (s : Set G)
    (hstable : ∀ g x, x ∈ s → g * x * g⁻¹ ∈ s) : (Subgroup.closure s).Normal := by
  refine ⟨fun n hn g => ?_⟩
  refine Subgroup.closure_induction
    (fun x hx => Subgroup.subset_closure (hstable g x hx)) ?_
    (fun x y _ _ ihx ihy => ?_) (fun x _ ihx => ?_) hn
  · simp
  · rw [← conj_mul]
    exact (Subgroup.closure s).mul_mem ihx ihy
  · rw [← conj_inv]
    exact (Subgroup.closure s).inv_mem ihx

variable [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]

/-- Every noncentral normal subgroup of the actual perfect central-simple
group is the whole group. -/
theorem normal_eq_top_of_not_le_center (H : Subgroup G) [H.Normal]
    (hH : ¬ H ≤ Subgroup.center G) : H = ⊤ := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hnormal : (H.map q).Normal :=
    Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · exfalso
    apply hH
    intro x hx
    have himage : q x ∈ H.map q := ⟨x, hx, rfl⟩
    rw [hbot] at himage
    exact (QuotientGroup.eq_one_iff x).mp himage
  · have hsup : H ⊔ Subgroup.center G = ⊤ := by
      have h := congrArg (Subgroup.comap q) htop
      simpa only [q, Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] using h
    apply top_unique
    rw [← Group.IsPerfect.commutator_eq_top, commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    have hx : x ∈ H ⊔ Subgroup.center G := by rw [hsup]; trivial
    have hy : y ∈ H ⊔ Subgroup.center G := by rw [hsup]; trivial
    obtain ⟨a, ha, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    obtain ⟨b, hb, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
    rw [Feit.commutator_mul_central_factors a b c d hc hd]
    exact Subgroup.commutator_le_self H (Subgroup.commutator_mem_commutator ha hb)

theorem closure_eq_top_of_conjugation_stable (s : Set G)
    (hstable : ∀ g x, x ∈ s → g * x * g⁻¹ ∈ s)
    (x : G) (hx : x ∈ s) (hxc : x ∉ Subgroup.center G) :
    Subgroup.closure s = ⊤ := by
  let : (Subgroup.closure s).Normal := closure_normal_of_conjugation_stable s hstable
  apply normal_eq_top_of_not_le_center
  intro hc
  exact hxc (hc (Subgroup.subset_closure hx))

end Feit.PerfectCentralSimpleGenerationR3
