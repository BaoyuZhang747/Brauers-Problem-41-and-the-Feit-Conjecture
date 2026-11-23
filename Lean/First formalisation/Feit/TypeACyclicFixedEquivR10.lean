import Feit.TypeACyclicMatrixReturnR10
import Feit.LangFixedTransporterR3

/-! Actual cyclic fixed-point groups and their literal zero-coordinate maps.
Only automorphisms of group points are inverted. The return automorphisms are
constructed in their ordered forms; no fixed-group equivalence is supplied. -/
noncomputable section
namespace Feit.TypeACyclicFixedEquivR10
open LangFixedTransporterR3
variable (G : Type) [Group G] (n : ℕ) (f wrap : MulAut G)

def rightAut : MulAut (Fin (n+1)→G) where
  toFun := TypeACyclicMatrixReturnR10.right n f wrap
  invFun x := Fin.lastCases (wrap.symm (x 0)) (fun i=>f.symm (x i.succ))
  left_inv x := by funext i; cases i using Fin.lastCases <;>
    simp [TypeACyclicMatrixReturnR10.right]
  right_inv x := by funext i; cases i using Fin.cases <;>
    simp [TypeACyclicMatrixReturnR10.right]
  map_mul' x y := by funext i; cases i using Fin.cases <;>
    simp [TypeACyclicMatrixReturnR10.right,map_mul]

def leftAut : MulAut (Fin (n+1)→G) where
  toFun := TypeACyclicMatrixReturnR10.left n f wrap
  invFun x := Fin.cases (wrap.symm (x (Fin.last n))) (fun i=>f.symm (x i.castSucc))
  left_inv x := by funext i; cases i using Fin.cases <;>
    simp [TypeACyclicMatrixReturnR10.left]
  right_inv x := by funext i; cases i using Fin.lastCases <;>
    simp [TypeACyclicMatrixReturnR10.left]
  map_mul' x y := by funext i; cases i using Fin.lastCases <;>
    simp [TypeACyclicMatrixReturnR10.left,map_mul]

def rightReturn : MulAut G := wrap*f^n
def leftReturn : MulAut G := f^n*wrap

theorem power_apply (m : ℕ) (x : G) : (f^m) x=f^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',MulAut.mul_apply,ih,Function.iterate_succ_apply']

theorem power_inverse_cancel (m : ℕ) (x : G) : (f^m) ((f.symm^m) x)=x := by
  have he : f^m*f.symm^m=1 := by
    change f^m*(f⁻¹)^m=1
    rw [inv_pow]
    exact mul_inv_cancel _
  exact (congrArg (fun a : MulAut G=>a x) he)

def forwardTuple (x : G) : Fin (n+1)→G := fun i=>(f^i.val) x
def backwardTuple (x : G) : Fin (n+1)→G := fun i=>(f.symm^i.val) x

theorem right_fixed_coordinates (x : fixedSubgroup (rightAut G n f wrap)) (i : Fin (n+1)) :
    x.val i=forwardTuple G n f (x.val 0) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hi := congrFun x.property i.succ
    change f (x.val i.castSucc)=x.val i.succ at hi
    rw [←hi,ih]
    change f ((f^i.val) (x.val 0))=(f^(i.val+1)) (x.val 0)
    rw [pow_succ',MulAut.mul_apply]

theorem left_fixed_coordinates (x : fixedSubgroup (leftAut G n f wrap)) (i : Fin (n+1)) :
    x.val i=backwardTuple G n f (x.val 0) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hi : f (x.val i.succ)=x.val i.castSucc :=
      (TypeACyclicMatrixReturnR10.left_castSucc n f wrap x.val i).symm.trans
        (congrFun x.property i.castSucc)
    have hs : x.val i.succ=f.symm (x.val i.castSucc) := by
      simpa only [MulEquiv.symm_apply_apply] using congrArg f.symm hi
    rw [hs,ih]
    change f.symm ((f.symm^i.val) (x.val 0))=(f.symm^(i.val+1)) (x.val 0)
    rw [pow_succ',MulAut.mul_apply]

theorem right_first_fixed (x : fixedSubgroup (rightAut G n f wrap)) :
    rightReturn G n f wrap (x.val 0)=x.val 0 := by
  have h0 := congrFun x.property 0
  change wrap (x.val (Fin.last n))=x.val 0 at h0
  rw [right_fixed_coordinates] at h0
  exact h0

theorem left_first_fixed (x : fixedSubgroup (leftAut G n f wrap)) :
    leftReturn G n f wrap (x.val 0)=x.val 0 := by
  have hlast : wrap (x.val 0)=x.val (Fin.last n) :=
    (TypeACyclicMatrixReturnR10.left_last n f wrap x.val).symm.trans
      (congrFun x.property (Fin.last n))
  change (f^n) (wrap (x.val 0))=x.val 0
  rw [hlast,left_fixed_coordinates]
  exact power_inverse_cancel G f n (x.val 0)

theorem forward_fixed (x : fixedSubgroup (rightReturn G n f wrap)) :
    rightAut G n f wrap (forwardTuple G n f x.val)=forwardTuple G n f x.val := by
  funext i
  cases i using Fin.cases with
  | zero => exact x.property
  | succ i =>
    change f ((f^i.val) x.val)=(f^(i.val+1)) x.val
    rw [pow_succ',MulAut.mul_apply]

theorem backward_fixed (x : fixedSubgroup (leftReturn G n f wrap)) :
    leftAut G n f wrap (backwardTuple G n f x.val)=backwardTuple G n f x.val := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    change TypeACyclicMatrixReturnR10.left n f wrap (backwardTuple G n f x.val) (Fin.last n)=_
    rw [TypeACyclicMatrixReturnR10.left_last]
    change wrap x.val=(f.symm^n) x.val
    apply (f^n).injective
    exact x.property.trans (power_inverse_cancel G f n x.val).symm
  | cast i =>
    change TypeACyclicMatrixReturnR10.left n f wrap (backwardTuple G n f x.val) i.castSucc=_
    rw [TypeACyclicMatrixReturnR10.left_castSucc]
    change f ((f.symm^(i.val+1)) x.val)=(f.symm^i.val) x.val
    rw [pow_succ',MulAut.mul_apply,MulEquiv.apply_symm_apply]

def rightEquiv : fixedSubgroup (rightAut G n f wrap)≃*fixedSubgroup (rightReturn G n f wrap) where
  toFun x := ⟨x.val 0,right_first_fixed G n f wrap x⟩
  invFun x := ⟨forwardTuple G n f x.val,forward_fixed G n f wrap x⟩
  left_inv x := Subtype.ext (funext (fun i=>(right_fixed_coordinates G n f wrap x i).symm))
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl

def leftEquiv : fixedSubgroup (leftAut G n f wrap)≃*fixedSubgroup (leftReturn G n f wrap) where
  toFun x := ⟨x.val 0,left_first_fixed G n f wrap x⟩
  invFun x := ⟨backwardTuple G n f x.val,backward_fixed G n f wrap x⟩
  left_inv x := Subtype.ext (funext (fun i=>(left_fixed_coordinates G n f wrap x i).symm))
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl

@[simp] theorem rightEquiv_zero (x : fixedSubgroup (rightAut G n f wrap)) :
    (rightEquiv G n f wrap x).val=x.val 0 := rfl

@[simp] theorem leftEquiv_zero (x : fixedSubgroup (leftAut G n f wrap)) :
    (leftEquiv G n f wrap x).val=x.val 0 := rfl

end Feit.TypeACyclicFixedEquivR10
