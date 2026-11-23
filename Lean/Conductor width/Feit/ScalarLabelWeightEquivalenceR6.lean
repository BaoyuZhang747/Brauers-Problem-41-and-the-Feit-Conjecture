import Feit.ScalarLabelProjectiveCentralizerR6

/-! Any literal eigenvalue equivalence preserving original multiplicities
lifts to the original matrix index, with every Fin coordinate unchanged. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelWeightEquivalenceR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open ScalarLabelProjectiveCentralizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (e : Equiv.Perm Lˣ)
  (he : ∀x,weight L phi d n lam (e x)=weight L phi d n lam x)
include he

theorem inverse_weights (x : Lˣ) : weight L phi d n lam (e.symm x)=weight L phi d n lam x := by
  have h := he (e.symm x)
  simpa only [e.apply_symm_apply] using h.symm

theorem image_mem (i : Index L phi d n lam) : e i.1.val∈fixedTorus phi d := by
  by_contra ht
  have hz : weight L phi d n lam (e i.1.val)=0 := by
    unfold weight
    rw [pointLabel_outside L phi d n lam _ ht]
    rfl
  rw [he] at hz
  have hi := i.2.isLt
  omega

def indexMap (i : Index L phi d n lam) : Index L phi d n lam :=
  ⟨⟨e i.1.val,image_mem L phi d n lam e he i⟩,⟨i.2.val,by rw [he];exact i.2.isLt⟩⟩

theorem indexMap_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam (indexMap L phi d n lam e he i)=e (eigenvalue L phi d n lam i) := rfl

def indexEquiv : Equiv.Perm (Index L phi d n lam) where
  toFun := indexMap L phi d n lam e he
  invFun := indexMap L phi d n lam e.symm (inverse_weights L phi d n lam e he)
  left_inv i := by
    have hx : (indexMap L phi d n lam e.symm (inverse_weights L phi d n lam e he)
        (indexMap L phi d n lam e he i)).1=i.1 := Subtype.ext (e.symm_apply_apply i.1.val)
    apply Sigma.ext hx
    exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus phi d => weight L phi d n lam x.val) hx)).mpr rfl
  right_inv i := by
    have hx : (indexMap L phi d n lam e he
        (indexMap L phi d n lam e.symm (inverse_weights L phi d n lam e he) i)).1=i.1 :=
      Subtype.ext (e.apply_symm_apply i.1.val)
    apply Sigma.ext hx
    exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus phi d => weight L phi d n lam x.val) hx)).mpr rfl

theorem indexEquiv_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam (indexEquiv L phi d n lam e he i)=e (eigenvalue L phi d n lam i) := rfl

theorem indexEquiv_symm_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam ((indexEquiv L phi d n lam e he).symm i)=e.symm (eigenvalue L phi d n lam i) := rfl

theorem indexEquiv_coordinate (i : Index L phi d n lam) :
    (indexEquiv L phi d n lam e he i).2.val=i.2.val := rfl

end Feit.ScalarLabelWeightEquivalenceR6
