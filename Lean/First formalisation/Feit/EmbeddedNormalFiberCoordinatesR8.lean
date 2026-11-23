import Feit.SkewLeviFiberEquiv
import Feit.OddDualityFiberGeometryR2

/-! The original embedded finite normal group, not a replacement fixed
group, supplies the nonsplit fibre coordinates. The normal pair retains
the literal original preimage of B and the diagonal retains the whole
centralizer. Every first coordinate lies in the actual cover N*B. -/
noncomputable section
namespace Feit.EmbeddedNormalFiberCoordinatesR8
variable {N A : Type} [Group N] [Group A]
variable (j : N →* A) (hj : Function.Injective j) (phi : A →* MulAut N)
variable (hc : ∀a n,j (phi a n)=a*j n*a⁻¹)

include hc in
theorem range_normal : j.range.Normal where
  conj_mem := by
    rintro x ⟨n,rfl⟩ a
    exact ⟨phi a n,hc a n⟩

variable [j.range.Normal]

def rangeEquiv : N ≃* j.range := MonoidHom.ofInjective hj

include hc in
theorem range_action (a : A) (n : N) :
    rangeEquiv j hj (phi a n)=conjugationAction j.range a (rangeEquiv j hj n) := by
  apply Subtype.ext
  exact hc a n

variable (B : Subgroup A)

include hc in
def semidirectEquiv : (N ⋊[phi.comp B.subtype] B) ≃*
    (j.range ⋊[SkewLeviFiberProduct.action j.range B] B) :=
  SemidirectProduct.congr (rangeEquiv j hj) (MulEquiv.refl B) (fun b=>by
    apply MulEquiv.ext
    intro n
    exact range_action j hj phi hc b n)

include hc in
def fiberEquiv : (N ⋊[phi.comp B.subtype] B) ≃*
    OddDualityFiberGeometryR2.Ambient j.range B :=
  (semidirectEquiv j hj phi hc B).trans (SkewLeviFiberProduct.equivalence j.range B)

theorem fiberEquiv_value (x : N ⋊[phi.comp B.subtype] B) :
    (fiberEquiv j hj phi hc B x).val=(j x.left*x.right.val,x.right) := rfl

def intersectionEquiv : B.comap j ≃* (j.range ⊓ B : Subgroup A) where
  toFun m := ⟨j m.val,⟨m.val,rfl⟩,m.property⟩
  invFun m := ⟨(rangeEquiv j hj).symm ⟨m.val,m.property.1⟩,by
    change j ((MonoidHom.ofInjective hj).symm ⟨m.val,m.property.1⟩)∈B
    rw [MonoidHom.apply_ofInjective_symm]
    exact m.property.2⟩
  left_inv m := by
    apply Subtype.ext
    exact (rangeEquiv j hj).symm_apply_apply m.val
  right_inv m := by
    apply Subtype.ext
    exact MonoidHom.apply_ofInjective_symm hj ⟨m.val,m.property.1⟩
  map_mul' m n := by
    apply Subtype.ext
    exact map_mul j m.val n.val

theorem intersectionEquiv_value (m : B.comap j) :
    (intersectionEquiv j hj B m).val=j m.val := rfl

theorem normal_coordinates (n : N) (m : B.comap j) :
    (fiberEquiv j hj phi hc B).symm
      (OddDualityFiberGeometryR2.normalInclusion j.range B
        (rangeEquiv j hj n,intersectionEquiv j hj B m))=
      (⟨n*m.val⁻¹,⟨j m.val,m.property⟩⟩ : N ⋊[phi.comp B.subtype] B) := by
  apply (fiberEquiv j hj phi hc B).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · change j n=j (n*m.val⁻¹)*j m.val
    rw [map_mul,map_inv]
    group
  · rfl

theorem diagonal_coordinates
    (hC : VirtualDiagonalCentralizer.centralizer j.range≤B)
    (c : VirtualDiagonalCentralizer.centralizer j.range) :
    (fiberEquiv j hj phi hc B).symm
      (VirtualDiagonalCentralizer.diagonalInclusion j.range B hC c)=
      (⟨1,⟨c.val,hC c.property⟩⟩ : N ⋊[phi.comp B.subtype] B) := by
  apply (fiberEquiv j hj phi hc B).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · change c.val=j 1*c.val
    rw [map_one,one_mul]
  · rfl

include hj phi hc in
theorem first_coordinate_mem_cover (x : OddDualityFiberGeometryR2.Ambient j.range B) :
    x.val.1∈j.range⊔B := by
  obtain ⟨y,rfl⟩ := (fiberEquiv j hj phi hc B).surjective x
  change j y.left*y.right.val∈j.range⊔B
  exact (j.range⊔B).mul_mem (Subgroup.mem_sup_left ⟨y.left,rfl⟩)
    (Subgroup.mem_sup_right y.right.property)

end Feit.EmbeddedNormalFiberCoordinatesR8
