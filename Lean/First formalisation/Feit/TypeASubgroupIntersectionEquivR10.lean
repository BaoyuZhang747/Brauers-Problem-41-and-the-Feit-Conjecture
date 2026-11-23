import Feit.LangFixedTransporterR3

/-! Restrict an actual subgroup equivalence using a proved membership equivalence. -/
noncomputable section
namespace Feit.TypeASubgroupIntersectionEquivR10
def intersectionEquiv {G Q : Type} [Group G] [Group Q]
    {K : Subgroup G} (e : K≃*Q) (S : Subgroup G) (T : Subgroup Q)
    (h : ∀x : K,e x∈T ↔ x.val∈S) : (S⊓K : Subgroup G)≃*T where
  toFun x := ⟨e ⟨x.val,x.property.2⟩,(h _).mpr x.property.1⟩
  invFun y := ⟨(e.symm y.val).val,(h _).mp (by
    rw [MulEquiv.apply_symm_apply]
    exact y.property),(e.symm y.val).property⟩
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e ⟨x.val,x.property.2⟩)).val=x.val
    exact congrArg (fun z : K=>z.val) (e.symm_apply_apply ⟨x.val,x.property.2⟩)
  right_inv y := by
    apply Subtype.ext
    change e (e.symm y.val)=y.val
    exact e.apply_symm_apply y.val
  map_mul' x y := by
    apply Subtype.ext
    change e (⟨x.val,x.property.2⟩ * ⟨y.val,y.property.2⟩)=_
    exact e.map_mul ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩

theorem intersectionEquiv_value {G Q : Type} [Group G] [Group Q]
    {K : Subgroup G} (e : K≃*Q) (S : Subgroup G) (T : Subgroup Q)
    (h : ∀x : K,e x∈T ↔ x.val∈S) (x : (S⊓K : Subgroup G)) :
    (intersectionEquiv e S T h x).val=e ⟨x.val,x.property.2⟩ := rfl

end Feit.TypeASubgroupIntersectionEquivR10
