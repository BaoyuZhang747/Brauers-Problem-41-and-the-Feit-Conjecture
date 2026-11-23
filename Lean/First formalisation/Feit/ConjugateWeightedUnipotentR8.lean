import Feit.CorrectedGraphUnipotentR6
import Feit.SubgroupActionRestrictionR8

/-! Literal positive weighted subgroups are preserved by centralizer-inner
and weight-reversing graph actions. Exact coordinate squares transport
this fact, and genuine subgroup generation extends it to the whole group. -/
noncomputable section
namespace Feit.ConjugateWeightedUnipotentR8
open Matrix GeneralLinearWeightCentralizerR6 WeightedUnipotentSubgroupsR2
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
  (w : I→ℤ) (r : ℤ) (hr : 0<r)

theorem inner_mem_iff (c : centralizer I w L) (g : GeneralLinearGroup I L) :
    c.val*g*c.val⁻¹∈unitSubgroup L w r hr ↔g∈unitSubgroup L w r hr := by
  constructor
  · intro hg
    have hh := CorrectedGraphUnipotentR6.centralizer_conjugates_unipotent I L w r hr c⁻¹ _ hg
    simpa only [Subgroup.coe_inv,inv_inv,inv_mul_cancel_left,mul_inv_cancel_right,mul_assoc,inv_mul_cancel,mul_one] using hh
  · exact CorrectedGraphUnipotentR6.centralizer_conjugates_unipotent I L w r hr c g

theorem inner_graph_mem_iff (e : Equiv.Perm I) (hw : ∀i,w (e i)=-w i)
    (c : centralizer I w L) (g : GeneralLinearGroup I L) :
    c.val*GeneralLinearCorrectedGraphR6.corrected I L e g*c.val⁻¹∈unitSubgroup L w r hr ↔
      g∈unitSubgroup L w r hr := by
  rw [inner_mem_iff I L w r hr]
  exact CorrectedGraphUnipotentR6.corrected_mem I L w e hw r hr g

theorem transported_graph_mem_iff {G : Type*} [Group G]
    (C : GeneralLinearGroup I L≃*G) (A : MulAut G)
    (e : Equiv.Perm I) (hw : ∀i,w (e i)=-w i) (c : centralizer I w L)
    (hsquare : ∀g,A (C g)=C (c.val*GeneralLinearCorrectedGraphR6.corrected I L e g*c.val⁻¹))
    (g : G) : A g∈(unitSubgroup L w r hr).map C.toMonoidHom ↔
      g∈(unitSubgroup L w r hr).map C.toMonoidHom := by
  have hm (x : GeneralLinearGroup I L) : C x∈(unitSubgroup L w r hr).map C.toMonoidHom ↔x∈unitSubgroup L w r hr := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact C.injective he ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  obtain ⟨x,rfl⟩ := C.surjective g
  rw [hsquare,hm,hm]
  exact inner_graph_mem_iff I L w r hr e hw c x

theorem transported_inner_mem_iff {G : Type*} [Group G]
    (C : GeneralLinearGroup I L≃*G) (A : MulAut G) (c : centralizer I w L)
    (hsquare : ∀g,A (C g)=C (c.val*g*c.val⁻¹)) (g : G) :
    A g∈(unitSubgroup L w r hr).map C.toMonoidHom ↔g∈(unitSubgroup L w r hr).map C.toMonoidHom := by
  have hm (x : GeneralLinearGroup I L) : C x∈(unitSubgroup L w r hr).map C.toMonoidHom ↔x∈unitSubgroup L w r hr := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact C.injective he ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  obtain ⟨x,rfl⟩ := C.surjective g
  rw [hsquare,hm,hm]
  exact inner_mem_iff I L w r hr c x

omit I L w r hr in
theorem generated_preserves {G N : Type*} [Group G] [Group N]
    (P : Subgroup G) (t : G) (A : ↥(P⊔Subgroup.zpowers t)→*MulAut N) (U : Subgroup N)
    (hP : ∀x (hx : x∈P),⟨x,Subgroup.mem_sup_left hx⟩∈SubgroupActionRestrictionR8.preserves A U)
    (ht : (⟨t,Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩ : ↥(P⊔Subgroup.zpowers t))∈
      SubgroupActionRestrictionR8.preserves A U) :
    ∀x : ↥(P⊔Subgroup.zpowers t),∀n,A x n∈U ↔n∈U := by
  let S := SubgroupActionRestrictionR8.preserves A U
  have hs : P⊔Subgroup.zpowers t≤S.map (P⊔Subgroup.zpowers t).subtype := by
    apply sup_le
    · intro x hx
      exact ⟨⟨x,Subgroup.mem_sup_left hx⟩,hP x hx,rfl⟩
    · apply Subgroup.zpowers_le.mpr
      exact ⟨⟨t,Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩,ht,rfl⟩
  intro x
  obtain ⟨y,hy,he⟩ := hs x.property
  have hxy : y=x := Subtype.ext he
  exact hxy ▸ hy
end Feit.ConjugateWeightedUnipotentR8
