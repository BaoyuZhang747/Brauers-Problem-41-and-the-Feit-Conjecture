import Feit.TypeAProjectiveOppositeCycleR8
import Mathlib.Algebra.Group.Fin.Basic

/-! The actual nonempty factor reversal rho(j)=-j, preserving factor zero.
The reversal conjugates left shift to right shift AND reverses all arrow
labels. This is a permutation of factors, never inverse Frobenius. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CycleFactorReversalR9

variable (r : ℕ)
abbrev Index := Fin (r+1)

def rho : Equiv.Perm (Index r) where
  toFun j := -j
  invFun j := -j
  left_inv j := neg_neg j
  right_inv j := neg_neg j

@[simp] theorem rho_apply (j : Index r) : rho r j=-j := rfl
@[simp] theorem rho_zero : rho r 0=0 := neg_zero
@[simp] theorem rho_rho (j : Index r) : rho r (rho r j)=j := neg_neg j

@[simp] theorem rho_last : rho r (Fin.last r)=1 := Fin.neg_last r
@[simp] theorem rho_one : rho r 1=Fin.last r := by
  apply Fin.ext
  exact Fin.coe_neg_one

def next (j : Index r) : Index r := j+1
def previous (j : Index r) : Index r := j-1

theorem rho_next_rho (j : Index r) : rho r (next r (rho r j))=previous r j := by
  simp [rho,next,previous,sub_eq_add_neg,add_comm]

theorem rho_previous_rho (j : Index r) : rho r (previous r (rho r j))=next r j := by
  simp [rho,next,previous,sub_eq_add_neg,add_comm]

@[simp] theorem previous_zero : previous r 0=Fin.last r := by
  apply Fin.ext
  simp [previous,Fin.coe_sub_one]

@[simp] theorem previous_succ (i : Fin r) : previous r i.succ=i.castSucc := by
  apply Fin.ext
  simp [previous,Fin.coe_sub_one]

@[simp] theorem next_last : next r (Fin.last r)=0 := by
  simp [next]

@[simp] theorem next_castSucc (i : Fin r) : next r i.castSucc=i.succ := by
  apply Fin.ext
  exact Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)

variable {T : Type*}
def reverse (x : Index r→T) : Index r→T := fun j=>x (rho r j)

@[simp] theorem reverse_zero (x : Index r→T) : reverse r x 0=x 0 := by
  simp [reverse]
@[simp] theorem reverse_reverse (x : Index r→T) : reverse r (reverse r x)=x := by
  funext j
  simp [reverse]

def leftWord (A : Index r→T→T) (x : Index r→T) : Index r→T :=
  fun j=>A j (x (next r j))

def rightWord (A : Index r→T→T) (x : Index r→T) : Index r→T :=
  fun j=>A j (x (previous r j))

/-- The same rho is applied to arrow labels and factor values. -/
theorem reversal_square (A : Index r→T→T) (x : Index r→T) :
    reverse r (leftWord r A (reverse r x))=rightWord r (reverse r A) x := by
  funext j
  change A (rho r j) (x (rho r (next r (rho r j))))=_
  rw [rho_next_rho]
  rfl

theorem reversal_intertwines (A : Index r→T→T) (x : Index r→T) :
    reverse r (leftWord r A x)=rightWord r (reverse r A) (reverse r x) := by
  simpa only [reverse_reverse] using reversal_square r A (reverse r x)

theorem fixed_iff (A : Index r→T→T) (x : Index r→T) :
    leftWord r A x=x ↔ rightWord r (reverse r A) (reverse r x)=reverse r x := by
  rw [←reversal_intertwines]
  constructor
  · intro h; rw [h]
  · intro h
    have hh:=congrArg (reverse r) h
    simpa only [reverse_reverse] using hh

/-- Pointwise geometry is carried with the same factor labels. -/
theorem predicate_iff (P : Index r→T→Prop) (x : Index r→T) :
    (∀j,P j (x j)) ↔ ∀j,reverse r P j (reverse r x j) := by
  constructor
  · intro h j; exact h (rho r j)
  · intro h j
    simpa only [reverse,rho_rho] using h (rho r j)

section Algebra
variable (G : Type*) [Group G]

def reverseMul : MulAut (Index r→G) where
  toFun := reverse r
  invFun := reverse r
  left_inv := reverse_reverse r
  right_inv := reverse_reverse r
  map_mul' x y := rfl

def leftAut (A : Index r→MulAut G) : MulAut (Index r→G) where
  toFun := leftWord r (fun j=>A j)
  invFun x j := (A (previous r j)).symm (x (previous r j))
  left_inv x := by
    funext j
    simp [leftWord,next,previous,sub_eq_add_neg]
  right_inv x := by
    funext j
    simp [leftWord,next,previous,sub_eq_add_neg]
  map_mul' x y := by funext j; exact map_mul (A j) _ _

def rightAut (A : Index r→MulAut G) : MulAut (Index r→G) where
  toFun := rightWord r (fun j=>A j)
  invFun x j := (A (next r j)).symm (x (next r j))
  left_inv x := by
    funext j
    simp [rightWord,next,previous,sub_eq_add_neg]
  right_inv x := by
    funext j
    simp [rightWord,next,previous,sub_eq_add_neg]
  map_mul' x y := by funext j; exact map_mul (A j) _ _

/-- The actual fixed groups are isomorphic by rho, retaining factor zero. -/
def fixedEquiv (A : Index r→MulAut G) :
    LangFixedTransporterR3.fixedSubgroup (leftAut r G A)≃*
      LangFixedTransporterR3.fixedSubgroup (rightAut r G (reverse r A)) where
  toFun x := ⟨reverse r x.val,(fixed_iff r (fun j=>A j) x.val).mp x.property⟩
  invFun x := ⟨reverse r x.val,(fixed_iff r (fun j=>A j) (reverse r x.val)).mpr (by
    have hx : rightWord r (reverse r (fun j=>⇑(A j))) x.val=x.val := x.property
    simpa only [reverse_reverse] using hx)⟩
  left_inv x := Subtype.ext (reverse_reverse r x.val)
  right_inv x := Subtype.ext (reverse_reverse r x.val)
  map_mul' x y := Subtype.ext rfl

@[simp] theorem fixedEquiv_zero (A : Index r→MulAut G)
    (x : LangFixedTransporterR3.fixedSubgroup (leftAut r G A)) :
    (fixedEquiv r G A x).val 0=x.val 0 := reverse_zero r x.val

/-- Full centralizers, with no connected-component restriction. -/
theorem centralizer_iff (s g : Index r→G) :
    g∈Subgroup.centralizer {s} ↔
      reverse r g∈Subgroup.centralizer {reverse r s} := by
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    change reverse r (g*s)=reverse r (s*g)
    exact congrArg (reverse r) h
  · intro h
    apply (reverseMul r G).injective
    change reverse r (g*s)=reverse r (s*g)
    exact h

end Algebra
end Feit.CycleFactorReversalR9
