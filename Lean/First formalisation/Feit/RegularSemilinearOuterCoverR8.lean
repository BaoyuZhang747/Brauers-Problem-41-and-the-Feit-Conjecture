import Feit.RegularSemilinearCoverR8
import Feit.SelectorStabilizerGeometryR2

/-! Outer generators determine coverage inside the genuine regular
extension. The regular kernel is retained; no automorphism-image quotient
is substituted for the extension. -/
noncomputable section
namespace Feit.RegularSemilinearOuterCoverR8
open RegularSemilinearExtensionR8 RegularSemilinearCoverR8
variable {G Q O : Type*} {N : Type} [Group G] [Group N] [Group Q] [Group O]
  (j : N→*G) (c : G→*MulAut N) (A : Q→*MulAut G) (B : Q→*MulAut N)
  (hj : Function.Injective j) (hc : ∀g n,j (c g n)=g*j n*g⁻¹)
  (hAB : ∀q n,j (B q n)=A q (j n))
  (pi : MulAut N→*O) (hker : pi.ker=c.range)

local notation "act" => action j c A B hj hc hAB

include hker in
theorem lift_in_upper (K : Subgroup (Extension A)) (alpha : MulAut N)
    (h : pi alpha∈K.map (pi.comp act)) :
    ∃x : upper A K,act x.val=alpha := by
  obtain ⟨k,hk,hpi⟩ := h
  have hz : alpha*(act k)⁻¹∈c.range := by
    rw [←hker]
    change pi (alpha*(act k)⁻¹)=1
    rw [map_mul,map_inv,show pi (act k)=pi alpha from hpi,mul_inv_cancel]
  obtain ⟨g,hg⟩ := hz
  refine ⟨⟨regular A g*k,(upper A K).mul_mem
    (Subgroup.mem_sup_left ⟨g,rfl⟩) (Subgroup.mem_sup_right hk)⟩,?_⟩
  rw [map_mul,action_regular,hg]
  group

include hker in
theorem stabilizer_image (chi : Irr N) (K : Subgroup (Extension A))
    (hE : (SelectorStabilizerGeometryR2.automorphisms chi).map pi≤K.map (pi.comp act)) :
    (((SelectorStabilizerGeometryR2.automorphisms chi).comap act)⊓upper A K).map act=
      SelectorStabilizerGeometryR2.automorphisms chi := by
  apply le_antisymm
  · rintro x ⟨g,hg,rfl⟩
    exact hg.1
  · intro alpha ha
    obtain ⟨x,hx⟩ := lift_in_upper j c A B hj hc hAB pi hker K alpha (hE ⟨alpha,ha,rfl⟩)
    exact ⟨x.val,⟨show act x.val∈SelectorStabilizerGeometryR2.automorphisms chi from hx.symm ▸ ha,x.property⟩,hx⟩

/- Two literal corrected generators suffice when their actual outer
classes generate the original stabilizer image. -/
include hker in
theorem stabilizer_image_two (chi : Irr N) (a t : Extension A)
    (hE : (SelectorStabilizerGeometryR2.automorphisms chi).map pi≤
      Subgroup.zpowers (pi (act a))⊔Subgroup.zpowers (pi (act t))) :
    (((SelectorStabilizerGeometryR2.automorphisms chi).comap act)⊓
      upper A (Subgroup.closure {a,t})).map act=
      SelectorStabilizerGeometryR2.automorphisms chi := by
  apply stabilizer_image j c A B hj hc hAB pi hker chi (Subgroup.closure {a,t})
  apply le_trans hE
  apply sup_le
  · apply Subgroup.zpowers_le.mpr
    exact ⟨a,Subgroup.subset_closure (by simp),rfl⟩
  · apply Subgroup.zpowers_le.mpr
    exact ⟨t,Subgroup.subset_closure (by simp),rfl⟩

end Feit.RegularSemilinearOuterCoverR8
