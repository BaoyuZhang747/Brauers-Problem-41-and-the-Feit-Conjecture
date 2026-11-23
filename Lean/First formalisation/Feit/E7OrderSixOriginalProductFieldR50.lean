import Feit.E7OrderSixOriginalLowerAmbientR50

/-! The original scalar Frobenius supplies the lower product action.
The prime cyclic factor is fixed and both torus coordinates use the SAME
positive scalar Frobenius. Its order is reflected by the literal first
torus coordinate; no product automorphism or product order is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalProductFieldR50

variable (G C : Type*) [Group G] [Group C]

def psi (phiC : MulAut C) : MulAut (G × (C × C)) :=
  (MulEquiv.refl G).prodCongr (phiC.prodCongr phiC)

theorem psi_apply (phiC : MulAut C) (x : G × (C × C)) :
    psi G C phiC x = (x.1, phiC x.2.1, phiC x.2.2) := rfl

/-- The injective action homomorphism keeps the same scalar field actor. -/
def psiHom : MulAut C →* MulAut (G × (C × C)) where
  toFun := psi G C
  map_one' := by
    apply MulEquiv.ext
    intro x
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    rfl

theorem psiHom_injective : Function.Injective (psiHom G C) := by
  intro a b h
  apply MulEquiv.ext
  intro c
  exact congrArg (fun e : MulAut (G × (C × C)) => (e (1,c,1)).2.1) h

theorem original_product_order (phiC : MulAut C) :
    orderOf (psi G C phiC) = orderOf phiC :=
  orderOf_injective (psiHom G C) (psiHom_injective G C) phiC

theorem original_positive_power (phiC : MulAut C) (p : ℕ)
    (hpositive : ∀ c, phiC c = c^p) (x : G × (C × C)) :
    psi G C phiC x = (x.1,x.2.1^p,x.2.2^p) := by
  rw [psi_apply, hpositive, hpositive]

set_option pp.maxSteps 20000 in
#check psi
set_option pp.maxSteps 20000 in
#check psi_apply
set_option pp.maxSteps 20000 in
#check psiHom
set_option pp.maxSteps 20000 in
#check psiHom_injective
set_option pp.maxSteps 20000 in
#check original_product_order
set_option pp.maxSteps 20000 in
#check original_positive_power
end Feit.E7OrderSixOriginalProductFieldR50
