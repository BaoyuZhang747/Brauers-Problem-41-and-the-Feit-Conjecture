import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

/-! Integral cyclic-cokernel elimination. After choosing coordinates on
the lattices, the forward pullbacks are arbitrary additive maps; none is
assumed invertible. The resulting isomorphism is induced by the literal
sum of successive pullbacks and its inverse by coordinate zero.
This is an algebraic calculation, not a Lusztig-series recognition input. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CyclicLatticeCokernelR8
variable (M : Type*) [AddCommGroup M]
variable (A : ℕ → M →+ M) (wrap : M →+ M)

def pullPrefix : ℕ → M →+ M
  | 0 => AddMonoidHom.id M
  | i+1 => (pullPrefix i).comp (A i)

@[simp] theorem prefix_zero (x : M) : pullPrefix M A 0 x=x := rfl
@[simp] theorem prefix_succ (i : ℕ) (x : M) :
    pullPrefix M A (i+1) x=pullPrefix M A i (A i x) := rfl

def shift (r : ℕ) : (Fin (r+1) → M) →+ (Fin (r+1) → M) where
  toFun x := Fin.lastCases (wrap (x 0)) (fun i => A i.val (x i.succ))
  map_zero' := by ext i; cases i using Fin.lastCases <;> simp
  map_add' x y := by ext i; cases i using Fin.lastCases <;> simp [map_add]

@[simp] theorem shift_castSucc (r : ℕ) (x : Fin (r+1) → M) (i : Fin r) :
    shift M A wrap r x i.castSucc=A i.val (x i.succ) := by
  simp [shift]
@[simp] theorem shift_last (r : ℕ) (x : Fin (r+1) → M) :
    shift M A wrap r x (Fin.last r)=wrap (x 0) := by simp [shift]

def difference (r : ℕ) : (Fin (r+1) → M) →+ (Fin (r+1) → M) :=
  shift M A wrap r-AddMonoidHom.id _
def monodromy (r : ℕ) : M →+ M := (pullPrefix M A r).comp wrap
def monodromyDifference (r : ℕ) : M →+ M := monodromy M A wrap r-AddMonoidHom.id M
def total (r : ℕ) : (Fin (r+1) → M) →+ M where
  toFun x := ∑i, pullPrefix M A i.val (x i)
  map_zero' := by simp
  map_add' x y := by simp [map_add, Finset.sum_add_distrib]
def insert (r : ℕ) (i : Fin (r+1)) : M →+ (Fin (r+1) → M) where
  toFun x := Pi.single i x
  map_zero' := by simp
  map_add' x y := Pi.single_add (f := fun _ : Fin (r+1) => M) i x y

@[simp] theorem total_insert (r : ℕ) (i : Fin (r+1)) (x : M) :
    total M A r (insert M r i x)=pullPrefix M A i.val x := by
  simp [total,insert,Pi.single_apply,apply_ite]

theorem total_difference (r : ℕ) (x : Fin (r+1) → M) :
    total M A r (difference M A wrap r x)=monodromyDifference M A wrap r (x 0) := by
  change total M A r (shift M A wrap r x-x)=_
  rw [map_sub]
  change (∑i : Fin (r+1), pullPrefix M A i.val (shift M A wrap r x i))-
    (∑i : Fin (r+1),pullPrefix M A i.val (x i))=_
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [shift_castSucc,shift_last,Fin.val_castSucc,Fin.val_succ,Fin.val_last,
    Fin.val_zero,prefix_zero,prefix_succ]
  change _ = pullPrefix M A r (wrap (x 0))-x 0
  abel

theorem difference_insert_succ (r : ℕ) (i : Fin r) (x : M) :
    difference M A wrap r (insert M r i.succ x)=
      insert M r i.castSucc (A i.val x)-insert M r i.succ x := by
  suffices h : shift M A wrap r (insert M r i.succ x)=
      insert M r i.castSucc (A i.val x) by
    change shift M A wrap r _-_=_; rw [h]; rfl
  ext j
  cases j using Fin.lastCases with
  | last => simp [insert,Pi.single_apply,Fin.castSucc_ne_last,Fin.succ_ne_zero]
  | cast j =>
    by_cases h : i=j
    · subst j; simp [insert]
    · simp [insert,Pi.single_apply,h,Ne.symm h]

theorem difference_insert_zero (r : ℕ) (x : M) :
    difference M A wrap r (insert M r 0 x)=
      insert M r (Fin.last r) (wrap x)-insert M r 0 x := by
  suffices h : shift M A wrap r (insert M r 0 x)=
      insert M r (Fin.last r) (wrap x) by
    change shift M A wrap r _-_=_; rw [h]; rfl
  ext j
  cases j using Fin.lastCases with
  | last => simp [insert]
  | cast j => simp [insert,Pi.single_apply,Fin.succ_ne_zero,Fin.castSucc_ne_last]

abbrev cyclicCokernel (r : ℕ) := (Fin (r+1) → M) ⧸ (difference M A wrap r).range
abbrev originalCokernel (r : ℕ) := M ⧸ (monodromyDifference M A wrap r).range
def quotientMap (r : ℕ) : (Fin (r+1) → M) →+ cyclicCokernel M A wrap r :=
  QuotientAddGroup.mk' _

theorem quotient_difference (r : ℕ) (x : Fin (r+1) → M) :
    quotientMap M A wrap r (difference M A wrap r x)=0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩

theorem quotient_insert (r : ℕ) (i : Fin (r+1)) (x : M) :
    quotientMap M A wrap r (insert M r i x)=
      quotientMap M A wrap r (insert M r 0 (pullPrefix M A i.val x)) := by
  induction i using Fin.induction generalizing x with
  | zero => rfl
  | succ i ih =>
    have h := quotient_difference M A wrap r (insert M r i.succ x)
    rw [difference_insert_succ,map_sub,sub_eq_zero] at h
    rw [←h,ih]
    rfl

theorem quotient_reconstruct (r : ℕ) (x : Fin (r+1) → M) :
    quotientMap M A wrap r x=quotientMap M A wrap r (insert M r 0 (total M A r x)) := by
  have hx : x=∑i : Fin (r+1),insert M r i (x i) := by
    ext j; simp [insert,Pi.single_apply,Finset.sum_apply]
  calc
    _ = ∑i : Fin (r+1),quotientMap M A wrap r (insert M r i (x i)) := by
      conv_lhs => rw [hx,map_sum]
    _ = ∑i : Fin (r+1),quotientMap M A wrap r
        (insert M r 0 (pullPrefix M A i.val (x i))) :=
      Finset.sum_congr rfl (fun i _=>quotient_insert M A wrap r i (x i))
    _ = _ := by rw [←map_sum,←map_sum]; rfl

theorem insert_monodromy_difference (r : ℕ) (x : M) :
    quotientMap M A wrap r (insert M r 0 (monodromyDifference M A wrap r x))=0 := by
  have h := quotient_difference M A wrap r (insert M r 0 x)
  rw [difference_insert_zero,map_sub,quotient_insert M A wrap r (Fin.last r)] at h
  change quotientMap M A wrap r (insert M r 0 (pullPrefix M A r (wrap x)-x))=0
  simpa only [map_sub,Fin.val_last] using h

def forward (r : ℕ) : cyclicCokernel M A wrap r →+ originalCokernel M A wrap r :=
  QuotientAddGroup.map _ _ (total M A r) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x 0,total_difference M A wrap r x |>.symm⟩)

def backward (r : ℕ) : originalCokernel M A wrap r →+ cyclicCokernel M A wrap r :=
  QuotientAddGroup.lift _ ((quotientMap M A wrap r).comp (insert M r 0)) (by
    rintro _ ⟨x,rfl⟩
    exact insert_monodromy_difference M A wrap r x)

@[simp] theorem forward_mk (r : ℕ) (x : Fin (r+1) → M) :
    forward M A wrap r (quotientMap M A wrap r x)=
      QuotientAddGroup.mk' (monodromyDifference M A wrap r).range (total M A r x) := rfl
@[simp] theorem backward_mk (r : ℕ) (x : M) :
    backward M A wrap r (QuotientAddGroup.mk' (monodromyDifference M A wrap r).range x)=
      quotientMap M A wrap r (insert M r 0 x) := rfl

def cokernelEquiv (r : ℕ) : cyclicCokernel M A wrap r ≃+ originalCokernel M A wrap r where
  toFun := forward M A wrap r
  invFun := backward M A wrap r
  left_inv x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (difference M A wrap r).range x
    change backward M A wrap r (forward M A wrap r (quotientMap M A wrap r x))=_
    rw [forward_mk,backward_mk]
    exact (quotient_reconstruct M A wrap r x).symm
  right_inv x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (monodromyDifference M A wrap r).range x
    rw [backward_mk,forward_mk,total_insert,Fin.val_zero,prefix_zero]
  map_add' := map_add (forward M A wrap r)

end Feit.CyclicLatticeCokernelR8
