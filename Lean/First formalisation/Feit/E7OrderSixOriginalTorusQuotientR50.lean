import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The faithful order-six lower group's actual torus quotient coordinates.
The precise original regular-embedding dictionary provides pi and the
two-coordinate torus tau with pi(tau(x,y))=y^2/x. The selected prime cyclic
subgroup is in ker(pi). The product, its normal membership and supplement
are derived here, not supplied as desired lower-group conclusions. -/
noncomputable section
namespace Feit.E7OrderSixOriginalTorusQuotientR50
variable {H G C : Type*} [Group H] [Group G] [CommGroup C]
  (j : G →* H) (tau : C × C →* H)
  (hcomm : ∀ g c, Commute (j g) (tau c))

def base : G × (C × C) →* H where
  toFun x := j x.1 * tau x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    exact (hcomm y.1 x.2).mul_mul_mul_comm (j x.1) (tau y.2)

theorem base_apply (g : G) (x y : C) :
    base j tau hcomm (g,x,y) = j g * tau (x,y) := rfl

theorem base_injective (hj : Function.Injective j) (htau : Function.Injective tau)
    (hdisjoint : Disjoint j.range tau.range) : Function.Injective (base j tau hcomm) := by
  intro x y h
  let a : j.range × tau.range := (⟨j x.1,⟨x.1,rfl⟩⟩,⟨tau x.2,⟨x.2,rfl⟩⟩)
  let b : j.range × tau.range := (⟨j y.1,⟨y.1,rfl⟩⟩,⟨tau y.2,⟨y.2,rfl⟩⟩)
  have he : a=b := Subgroup.mul_injective_of_disjoint hdisjoint h
  exact Prod.ext (hj (congrArg (fun t : j.range × tau.range => (t.1 : H)) he))
    (htau (congrArg (fun t : j.range × tau.range => (t.2 : H)) he))

variable (pi : H →* C) (hjN : ∀ g, pi (j g)=1)
  (htauQ : ∀ x y, pi (tau (x,y))=y^2/x)

include hjN htauQ in
theorem original_base_quotient (g : G) (x y : C) :
    pi (base j tau hcomm (g,x,y))=y^2/x := by
  rw [base_apply,map_mul,hjN,one_mul,htauQ]

include hjN htauQ in
theorem original_base_normal (g : G) (x y : C) :
    base j tau hcomm (g,x,y) ∈ pi.ker ↔ x=y^2 := by
  change pi (base j tau hcomm (g,x,y))=1 ↔ x=y^2
  rw [original_base_quotient j tau hcomm pi hjN htauQ,div_eq_one]
  exact eq_comm

include hjN htauQ in
theorem original_base_supplement : pi.ker ⊔ (base j tau hcomm).range = ⊤ := by
  apply top_unique
  intro h _
  let b := base j tau hcomm (1,(pi h)⁻¹,1)
  have hbQ : pi b=pi h := by
    simpa only [one_pow,one_div,inv_inv] using
      original_base_quotient j tau hcomm pi hjN htauQ (1 : G) (pi h)⁻¹ 1
  have hn : h*b⁻¹ ∈ pi.ker := by
    change pi (h*b⁻¹)=1
    rw [map_mul,map_inv,hbQ,mul_inv_cancel]
  have hb : b ∈ (base j tau hcomm).range := ⟨(1,(pi h)⁻¹,1),rfl⟩
  have hnb := (pi.ker ⊔ (base j tau hcomm).range).mul_mem
    (Subgroup.mem_sup_left hn)
    (Subgroup.mem_sup_right hb)
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using hnb

theorem original_base_scalar (c : C) : base j tau hcomm (1,1,c)=tau (1,c) := by
  rw [base_apply,map_one,one_mul]

#check base
#check base_apply
#check base_injective
#check original_base_quotient
#check original_base_normal
#check original_base_supplement
#check original_base_scalar

end Feit.E7OrderSixOriginalTorusQuotientR50
