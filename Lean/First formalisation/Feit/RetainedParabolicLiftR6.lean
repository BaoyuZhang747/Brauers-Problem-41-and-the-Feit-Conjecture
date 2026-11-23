import Feit.ParabolicAutomorphismSupplementR6
import Feit.FiniteHeisenbergIsomorphismR3

/-! Retain the genuine ambient lift of the chosen parabolic-preserving
factor. Its preservation of the ambient normalizer is derived from the
literal square, rather than supplied as an additional assumption. -/

noncomputable section
namespace Feit.RetainedParabolicLiftR6

variable {G N : Type*} [Group G] [Group N] [Finite N]
  (j : N →* G) (hj : Function.Injective j) (c : G →* MulAut N)
  (hconj : ∀ (g : G) (x : N), j (c g x)=g*j x*g⁻¹)
  (U : Subgroup N) (P : Subgroup G)
  (cover : ∀ g : G, ∃ n : N, ∃ p : P, g=j n*p.val)
  (hP : ∀ p : P, c p.val ∈ BKNT.subgroupAutomorphisms U)

include hj hconj cover hP in
theorem inner_subgroup_lift_factor (a : MulAut N)
    (ha : LiftedPairFactorizationR6.HasLiftPairFactor j c (BKNT.subgroupAutomorphisms U) a) :
    ∃ n : N, ∃ b : BKNT.subgroupAutomorphisms U, a=MulAut.conj n*b.val ∧
      ∃ E : MulAut G, ∀ x, E (j x)=j (b.val x) := by
  obtain ⟨E,hE,g,u,he⟩ := ha
  obtain ⟨n,b,hab⟩ := ParabolicAutomorphismSupplementR6.inner_subgroup_factor
    j hj c hconj U P cover hP a ⟨E,hE,g,u,he⟩
  refine ⟨n,b,hab,MulAut.conj ((j n)⁻¹)*E,?_⟩
  intro x
  change (j n)⁻¹*E (j x)*((j n)⁻¹)⁻¹=j (b.val x)
  have hs : a x=n*b.val x*n⁻¹ := by rw [hab]; rfl
  rw [hE,hs,map_mul,map_mul,map_inv]
  simp only [inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

include hj hconj cover hP in
theorem generated_inner_subgroup_lift_factor (T : Set (MulAut N))
    (hT : ∀ a ∈ T, LiftedPairFactorizationR6.HasLiftPairFactor
      j c (BKNT.subgroupAutomorphisms U) a)
    (a : MulAut N) (ha : a ∈ Subgroup.closure T) :
    ∃ n : N, ∃ b : BKNT.subgroupAutomorphisms U, a=MulAut.conj n*b.val ∧
      ∃ E : MulAut G, ∀ x, E (j x)=j (b.val x) :=
  inner_subgroup_lift_factor j hj c hconj U P cover hP a
    (LiftedPairFactorizationR6.closure_hasLiftPairFactor j hj c hconj
      (BKNT.subgroupAutomorphisms U) T hT a ha)

variable (b : BKNT.subgroupAutomorphisms U) (E : MulAut G)
  (hE : ∀ x, E (j x)=j (b.val x))

include hE in
theorem image_mem_iff (x : G) : E x ∈ U.map j ↔ x ∈ U.map j := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hback : E (j (b.val.symm u))=j u := by rw [hE,b.val.apply_symm_apply]
    have hx : x=j (b.val.symm u) := E.injective (he.symm.trans hback.symm)
    refine ⟨b.val.symm u,?_,hx.symm⟩
    apply (b.property (b.val.symm u)).mp
    change b.val (b.val.symm u) ∈ (U : Set N)
    rw [b.val.apply_symm_apply]
    exact hu
  · rintro ⟨u,hu,rfl⟩
    exact ⟨b.val u,(b.property u).mpr hu,(hE u).symm⟩

include hE in
theorem image_map_eq : (U.map j).map E.toMonoidHom=U.map j := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (image_mem_iff j U b E hE y).mpr hy
  · intro hx
    refine ⟨E.symm x,?_,E.apply_symm_apply x⟩
    apply (image_mem_iff j U b E hE (E.symm x)).mp
    simpa only [E.apply_symm_apply] using hx

include hE in
theorem range_mem_iff (x : G) : E x ∈ j.range ↔ x ∈ j.range := by
  let bt : BKNT.subgroupAutomorphisms (⊤ : Subgroup N) := ⟨b.val,by intro y; simp⟩
  have h := image_mem_iff j (⊤ : Subgroup N) bt E hE x
  simpa only [← MonoidHom.range_eq_map] using h

include hE in
theorem normalizer_mem_iff (x : G) :
    E x ∈ Subgroup.normalizer (U.map j) ↔ x ∈ Subgroup.normalizer (U.map j) := by
  have he := Subgroup.map_normalizer_eq_of_bijective (U.map j)
    (f := E.toMonoidHom) E.bijective
  rw [image_map_eq j U b E hE] at he
  calc
    E x ∈ Subgroup.normalizer (U.map j) ↔
        E x ∈ (Subgroup.normalizer (U.map j)).map E.toMonoidHom := by rw [he]
    _ ↔ x ∈ Subgroup.normalizer (U.map j) :=
      Subgroup.mem_map_iff_mem (f := E.toMonoidHom) E.injective

end Feit.RetainedParabolicLiftR6
