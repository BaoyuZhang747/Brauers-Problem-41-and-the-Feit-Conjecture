import Feit.TwoStepWordExtensionR7

/-! Left correction inside the actual Frobenius-stable subgroup. The full
matrix defect is retained, and no source-point or character-series invariance
is asserted after this correction. -/
noncomputable section
namespace Feit.LeftCentralizerRationalizationR7
variable {G : Type*} [Group G]

theorem exists_left_fixed (M : Subgroup G) (F : MulAut G) (tau : MulAut M)
    (hsquare : ∀m : M,(tau m).val=F m.val)
    (hLang : Function.Surjective (fun m : M => m⁻¹*tau m))
    (y : G) (hdefect : y*(F y)⁻¹∈M) :
    ∃l : M,F (l.val*y)=l.val*y := by
  obtain ⟨l,hl⟩ := hLang ⟨y*(F y)⁻¹,hdefect⟩
  have hv := congrArg Subtype.val hl
  change l.val⁻¹*(tau l).val=y*(F y)⁻¹ at hv
  rw [hsquare] at hv
  refine ⟨l,?_⟩
  rw [map_mul]
  calc
    F l.val*F y=l.val*(l.val⁻¹*F l.val)*F y := by group
    _=l.val*(y*(F y)⁻¹)*F y := by rw [hv]
    _=l.val*y := by group

theorem join_zpowers_left (M : Subgroup G) (m a : G) (hm : m∈M) :
    M⊔Subgroup.zpowers (m*a)=M⊔Subgroup.zpowers a := by
  apply le_antisymm
  · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
    exact (M⊔Subgroup.zpowers a).mul_mem (Subgroup.mem_sup_left hm)
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers a))
  · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
    have hx := (M⊔Subgroup.zpowers (m*a)).mul_mem
      ((M⊔Subgroup.zpowers (m*a)).inv_mem (Subgroup.mem_sup_left hm))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers (m*a)))
    simpa only [inv_mul_cancel_left] using hx

theorem middle_left (M : Subgroup G) (m t r : G) (hm : m∈M) :
    TwoStepWordExtensionR7.middle M (m*t) r=TwoStepWordExtensionR7.middle M t r := by
  change M⊔Subgroup.closure {m*t,r}=M⊔Subgroup.closure {t,r}
  rw [←Set.singleton_union,←Set.singleton_union,Subgroup.closure_union,Subgroup.closure_union]
  simp only [←Subgroup.zpowers_eq_closure]
  rw [←sup_assoc,←sup_assoc,join_zpowers_left M m t hm]

theorem upper_left (M : Subgroup G) (m l t r a : G) (hm : m∈M) (hl : l∈M) :
    TwoStepWordExtensionR7.upper M (m*t) r (l*a)=TwoStepWordExtensionR7.upper M t r a := by
  change TwoStepWordExtensionR7.middle M (m*t) r⊔Subgroup.zpowers (l*a)=_
  rw [middle_left M m t r hm,join_zpowers_left _ l a
    (TwoStepWordExtensionR7.le_middle M t r hl)]
  rfl
theorem corrected_commutes (F a : MulAut G) (y : G)
    (hy : F y=y) (ha : Commute a F) : Commute (MulAut.conj y*a) F := by
  change (MulAut.conj y*a)*F=F*(MulAut.conj y*a)
  apply MulEquiv.ext
  intro x
  have hc : a (F x)=F (a x) := congrArg (fun b : MulAut G => b x) ha.eq
  change y*a (F x)*y⁻¹=F (y*a x*y⁻¹)
  rw [map_mul,map_mul,map_inv,hy,hc]

end Feit.LeftCentralizerRationalizationR7
