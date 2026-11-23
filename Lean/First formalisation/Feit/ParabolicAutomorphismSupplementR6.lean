import Feit.LiftedPairFactorizationR6

/-! Correct an actual ambient-conjugation factor into an inner factor in N
using G=N*P. This is the subgroup part of marked_parabolic242--254.
Only concrete generator lifts and subgroup preservation remain to be supplied. -/

noncomputable section
namespace Feit.ParabolicAutomorphismSupplementR6

variable {G N : Type*} [Group G] [Group N] [Finite N]
  (j : N →* G) (hj : Function.Injective j) (c : G →* MulAut N)
  (hconj : ∀ (g : G) (x : N), j (c g x)=g*j x*g⁻¹)
  (U : Subgroup N) (P : Subgroup G)
  (cover : ∀ g : G, ∃ n : N, ∃ p : P, g=j n*p.val)
  (hP : ∀ p : P, c p.val ∈ BKNT.subgroupAutomorphisms U)

include hj hconj cover hP in
theorem inner_subgroup_factor (a : MulAut N)
    (ha : LiftedPairFactorizationR6.HasLiftPairFactor j c (BKNT.subgroupAutomorphisms U) a) :
    ∃ n : N, ∃ b : BKNT.subgroupAutomorphisms U, a=MulAut.conj n*b.val := by
  obtain ⟨E,hE,g,b,hab⟩ := ha
  obtain ⟨n,p,hg⟩ := cover g
  have hc : c (j n)=MulAut.conj n := by
    ext x
    apply hj
    rw [hconj]
    simp only [MulAut.conj_apply,map_mul,map_inv]
  have hres : c p.val*b.val ∈ BKNT.subgroupAutomorphisms U :=
    (BKNT.subgroupAutomorphisms U).mul_mem (hP p) b.property
  refine ⟨n,⟨c p.val*b.val,hres⟩,?_⟩
  rw [hab,hg,map_mul,hc,mul_assoc]

include hj hconj cover hP in
theorem generated_inner_subgroup_factor (T : Set (MulAut N))
    (hT : ∀ a ∈ T, LiftedPairFactorizationR6.HasLiftPairFactor
      j c (BKNT.subgroupAutomorphisms U) a)
    (a : MulAut N) (ha : a ∈ Subgroup.closure T) :
    ∃ n : N, ∃ b : BKNT.subgroupAutomorphisms U, a=MulAut.conj n*b.val :=
  inner_subgroup_factor j hj c hconj U P cover hP a
    (LiftedPairFactorizationR6.closure_hasLiftPairFactor j hj c hconj
      (BKNT.subgroupAutomorphisms U) T hT a ha)

end Feit.ParabolicAutomorphismSupplementR6
