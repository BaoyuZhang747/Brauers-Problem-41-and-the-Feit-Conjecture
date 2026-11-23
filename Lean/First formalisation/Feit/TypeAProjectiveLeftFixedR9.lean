import Feit.TypeAProjectiveLeftParameterR9

/-! Every fixed tuple of the actual LEFT PGL word is recovered from its
zeroth coordinate by the reversed forward arrows. The resulting fixed-group
isomorphism names the literal return word; no old-source return identity is
assumed or inferred. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveLeftFixedR9
open Matrix CycleFactorReversalR9 TypeAProjectiveOppositeCycleR8
open TypeAProjectiveFactorReversalR9 TypeAProjectiveLeftParameterR9
variable (r : ℕ) (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
variable (A : Index r→MulAut (ProjGenLinGroup I L))

theorem coordinates (x : Index r→ProjGenLinGroup I L)
    (hx : leftAut r (ProjGenLinGroup I L) A x=x) (j : Index r) :
    x j=forwardAction I L (rightSteps r I L (reverse r A)) (rho r j).val (x 0) := by
  have hh := TypeAProjectiveOppositeCycleR8.fixed_coordinates I L
    (rightSteps r I L (reverse r A)) (A 0) r (reverse r x)
    ((actual_left_fixed r I L A x).mp hx) (rho r j)
  simpa only [reverse,rho_rho,rho_zero,forwardTuple] using hh

theorem return_fixed (x : Index r→ProjGenLinGroup I L)
    (hx : leftAut r (ProjGenLinGroup I L) A x=x) :
    returnAction I L (rightSteps r I L (reverse r A)) (A 0) r (x 0)=x 0 := by
  have hrev := (actual_left_fixed r I L A x).mp hx
  have hcoords : reverse r x=forwardTuple I L (rightSteps r I L (reverse r A)) r (x 0) := by
    funext j
    simpa only [reverse,rho_rho,forwardTuple] using coordinates r I L A x hx (rho r j)
  exact (forward_fixed_iff I L _ (A 0) r (x 0)).mp (by rw [←hcoords]; exact hrev)

def fixedEquiv :
    LangFixedTransporterR3.fixedSubgroup (leftAut r (ProjGenLinGroup I L) A)≃*
      LangFixedTransporterR3.fixedSubgroup
        (returnAction I L (rightSteps r I L (reverse r A)) (A 0) r) where
  toFun x := ⟨x.val 0,return_fixed r I L A x.val x.property⟩
  invFun s := parameter r I L A s.val s.property
  left_inv x := by
    apply Subtype.ext
    funext j
    exact (coordinates r I L A x.val x.property j).symm
  right_inv s := Subtype.ext (parameter_zero r I L A s.val s.property)
  map_mul' x y := Subtype.ext rfl

@[simp] theorem fixedEquiv_zero
    (x : LangFixedTransporterR3.fixedSubgroup (leftAut r (ProjGenLinGroup I L) A)) :
    (fixedEquiv r I L A x).val=x.val 0 := rfl

@[simp] theorem fixedEquiv_inverse
    (s : LangFixedTransporterR3.fixedSubgroup
      (returnAction I L (rightSteps r I L (reverse r A)) (A 0) r)) :
    (fixedEquiv r I L A).symm s=parameter r I L A s.val s.property := rfl

end Feit.TypeAProjectiveLeftFixedR9
