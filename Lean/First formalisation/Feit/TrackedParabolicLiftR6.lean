import Feit.RetainedParabolicLiftR6

/-! Ambient generator provenance is retained through closure and through
the final correction by an inner automorphism of the original lower group. -/

noncomputable section
namespace Feit.TrackedParabolicLiftR6

variable {G N : Type*} [Group G] [Group N] [Finite N]
  (j : N →* G) (hj : Function.Injective j) (c : G →* MulAut N)
  (hconj : ∀ (g : G) (x : N), j (c g x)=g*j x*g⁻¹)
  (U : Subgroup N) (A : Subgroup (MulAut G))

def trackedSubgroup : Subgroup (MulAut N) where
  carrier := fun a =>
    LiftedPairFactorizationR6.HasLiftPairFactor j c (BKNT.subgroupAutomorphisms U) a ∧
      ∃ E : A, ∀ x, E.val (j x)=j (a x)
  one_mem' := by
    refine ⟨?_,1,fun _ => rfl⟩
    exact (LiftedPairFactorizationR6.factorSubgroup j hj c hconj
      (BKNT.subgroupAutomorphisms U)).one_mem
  mul_mem' := by
    rintro a b ⟨ha,E,hE⟩ ⟨hb,F,hF⟩
    refine ⟨LiftedPairFactorizationR6.factor_mul j hj c hconj _ ha hb,E*F,?_⟩
    intro x
    change E.val (F.val (j x))=j (a (b x))
    rw [hF,hE]
  inv_mem' := by
    rintro a ⟨ha,E,hE⟩
    refine ⟨LiftedPairFactorizationR6.factor_inv j hj c hconj _ ha,E⁻¹,?_⟩
    intro x
    apply E.val.injective
    change E.val (E.val.symm (j x))=E.val (j (a.symm x))
    rw [E.val.apply_symm_apply,hE,a.apply_symm_apply]

theorem tracked_of_generators (T : Set (MulAut N))
    (hT : ∀ a ∈ T,
      LiftedPairFactorizationR6.HasLiftPairFactor j c (BKNT.subgroupAutomorphisms U) a ∧
        ∃ E : A, ∀ x, E.val (j x)=j (a x))
    (a : MulAut N) (ha : a ∈ Subgroup.closure T) :
    a ∈ trackedSubgroup j hj c hconj U A :=
  ((Subgroup.closure_le (trackedSubgroup j hj c hconj U A)).mpr hT) ha

variable (P : Subgroup G)
  (cover : ∀ g : G, ∃ n : N, ∃ p : P, g=j n*p.val)
  (hP : ∀ p : P, c p.val ∈ BKNT.subgroupAutomorphisms U)
  (hinner : ∀ g : G, MulAut.conj g ∈ A)

include hj hconj cover hP hinner in
theorem inner_subgroup_tracked_factor (a : MulAut N)
    (ha : a ∈ trackedSubgroup j hj c hconj U A) :
    ∃ n : N, ∃ b : BKNT.subgroupAutomorphisms U, a=MulAut.conj n*b.val ∧
      ∃ E : A, ∀ x, E.val (j x)=j (b.val x) := by
  obtain ⟨hfactor,E,hE⟩ := ha
  obtain ⟨n,b,hab⟩ := ParabolicAutomorphismSupplementR6.inner_subgroup_factor
    j hj c hconj U P cover hP a hfactor
  refine ⟨n,b,hab,⟨MulAut.conj ((j n)⁻¹)*E.val,A.mul_mem (hinner _) E.property⟩,?_⟩
  intro x
  change (j n)⁻¹*E.val (j x)*((j n)⁻¹)⁻¹=j (b.val x)
  have hs : a x=n*b.val x*n⁻¹ := by rw [hab]; rfl
  rw [hE,hs,map_mul,map_mul,map_inv]
  simp only [inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

end Feit.TrackedParabolicLiftR6
