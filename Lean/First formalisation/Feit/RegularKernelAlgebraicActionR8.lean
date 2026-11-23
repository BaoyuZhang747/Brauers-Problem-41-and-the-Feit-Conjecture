import Feit.RegularMatrixExtensionActionR8

/-! Literal algebraic action of a subgroup of a regular extension. The
preferred action is retained as a homomorphism on that actual subgroup. -/
noncomputable section
namespace Feit.RegularKernelAlgebraicActionR8
variable {G Q H : Type*} [Group G] [Group Q] [Group H]
  (A : Q→*MulAut G) (E : Subgroup (SemidirectProduct G Q A))
  (j : G→*H) (B : E→*MulAut H)
  (hAB : ∀x : E,∀g,j (A x.val.right g)=B x (j g))

def action : E→*MulAut H where
  toFun x := MulAut.conj (j x.val.left)*B x
  map_one' := by
    change MulAut.conj (j 1)*B 1=1
    rw [map_one,map_one,map_one,mul_one]
  map_mul' x y := by
    apply MulEquiv.ext
    intro h
    change j (x.val.left*A x.val.right y.val.left)*B (x*y) h*
      (j (x.val.left*A x.val.right y.val.left))⁻¹=
        j x.val.left*B x (j y.val.left*B y h*(j y.val.left)⁻¹)*(j x.val.left)⁻¹
    rw [map_mul,map_mul,hAB,map_mul,map_mul,map_inv]
    change (j x.val.left*B x (j y.val.left))*B x (B y h)*
      (j x.val.left*B x (j y.val.left))⁻¹=
        j x.val.left*(B x (j y.val.left)*B x (B y h)*(B x (j y.val.left))⁻¹)*(j x.val.left)⁻¹
    group

theorem action_apply (x : E) (h : H) :
    action A E j B hAB x h=j x.val.left*B x h*(j x.val.left)⁻¹ := rfl

theorem inclusion_square (x : E) (g : G) :
    action A E j B hAB x (j g)=j (RegularMatrixExtensionActionR8.regularGAction A x.val g) := by
  rw [action_apply,RegularMatrixExtensionActionR8.regularGAction_element,map_mul,map_mul,map_inv,hAB]

theorem action_regular (g : G) (hg : (SemidirectProduct.inl g : SemidirectProduct G Q A)∈E)
    (hB : B ⟨SemidirectProduct.inl g,hg⟩=1) :
    action A E j B hAB ⟨SemidirectProduct.inl g,hg⟩=MulAut.conj (j g) := by
  change MulAut.conj (j g)*B ⟨SemidirectProduct.inl g,hg⟩=_
  rw [hB,mul_one]

theorem action_central (x : E) (hc : j x.val.left∈Subgroup.center H) (hB : B x=1) :
    action A E j B hAB x=1 := by
  apply MulEquiv.ext
  intro h
  rw [action_apply,hB,MulAut.one_apply]
  change j x.val.left*h*(j x.val.left)⁻¹=h
  rw [←(Subgroup.mem_center_iff.mp hc) h,mul_assoc,mul_inv_cancel,mul_one]

end Feit.RegularKernelAlgebraicActionR8
