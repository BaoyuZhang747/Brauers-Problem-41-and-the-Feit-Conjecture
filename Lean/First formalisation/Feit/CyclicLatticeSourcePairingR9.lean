import Feit.RationalLatticeDifferenceSquareR9
import Feit.CyclicOppositeCokernelR8

/-! The literal cyclic integral cokernel isomorphism preserves the actual
fractional/SAME-psi sourcepoint pairing at coordinate zero. Periods of the
cycle and first return may differ. Geometric torus recognition is separate. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicLatticeSourcePairingR9
open CyclicLatticeCokernelR8
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
  (p : X →+ Y →+ ℤ)

def productPair (r : ℕ) : (Fin (r+1) → X) →+ (Fin (r+1) → Y) →+ ℤ where
  toFun x :=
    { toFun y := ∑ i,p (x i) (y i)
      map_zero' := by simp
      map_add' y z := by simp [map_add,Finset.sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' x z := by ext y; simp [map_add,Finset.sum_add_distrib]

theorem productPair_insert (r : ℕ) (x : Fin (r+1) → X) (y : Y) :
    productPair X Y p r x (insert Y r 0 y) = p (x 0) y := by
  simp [productPair,CyclicLatticeCokernelR8.insert,Pi.single_apply,apply_ite]

variable (A : ℕ → X →+ X) (wrap : X →+ X)
  (dualA : ℕ → Y →+ Y) (dualWrap : Y →+ Y)
  (hA : ∀ i x y,p (A i x) y=p x (dualA i y))
  (hwrap : ∀ x y,p (wrap x) y=p x (dualWrap y))

include hA in
theorem prefix_adjoint (r : ℕ) (x : X) (y : Y) :
    p (pullPrefix X A r x) y=p x (CyclicOppositeCokernelR8.pushPrefix Y dualA r y) := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    rw [prefix_succ,ih,hA]
    rfl

include hA hwrap in
theorem return_adjoint (r : ℕ) (x : X) (y : Y) :
    p (monodromy X A wrap r x) y =
      p x (CyclicOppositeCokernelR8.firstReturn Y dualA dualWrap r y) := by
  change p (pullPrefix X A r (wrap x)) y = _
  rw [prefix_adjoint X Y p A dualA hA,hwrap]
  rfl

include hA hwrap in
theorem shift_adjoint (r : ℕ) (x : Fin (r+1) → X) (y : Fin (r+1) → Y) :
    productPair X Y p r (shift X A wrap r x) y =
      productPair X Y p r x (CyclicOppositeCokernelR8.shift Y dualA dualWrap r y) := by
  change (∑ i,p (shift X A wrap r x i) (y i)) =
    ∑ i,p (x i) (CyclicOppositeCokernelR8.shift Y dualA dualWrap r y i)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [shift_castSucc,shift_last,CyclicOppositeCokernelR8.shift_zero,
    CyclicOppositeCokernelR8.shift_succ,hA,hwrap]
  exact add_comm _ _

def zeroCoordinate (r : ℕ) : (Fin (r+1) → X) →+ X where
  toFun x := x 0
  map_zero' := rfl
  map_add' _ _ := rfl

def cycleEnd (r : ℕ) : AddMonoid.End (Fin (r+1) → X) := shift X A wrap r

def returnEnd (r : ℕ) : AddMonoid.End X := monodromy X A wrap r

variable (r m n : ℕ) (c d : ℤ) (hc : (c : ℚ)≠1) (hd : (d : ℚ)≠1)
  (hcycle : (cycleEnd X A wrap r)^m = c • (1 : AddMonoid.End (Fin (r+1) → X)))
  (hreturn : (returnEnd X A wrap r)^n = d • (1 : AddMonoid.End X))
  (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell) (hcop' : (d-1).natAbs.Coprime ell)

theorem source_pairing_square (x : cyclicCokernel X A wrap r) (y : Y) :
    RationalLatticeSourcePointsR8.points (Fin (r+1) → X) (Fin (r+1) → Y)
      (productPair X Y p r) (shift X A wrap r)
      (CyclicOppositeCokernelR8.shift Y dualA dualWrap r)
      m c hc hcycle (shift_adjoint X Y p A wrap dualA dualWrap hA hwrap r)
      L ell psi hcop x (insert Y r 0 y) =
    RationalLatticeSourcePointsR8.points X Y p (monodromy X A wrap r)
      (CyclicOppositeCokernelR8.firstReturn Y dualA dualWrap r)
      n d hd hreturn (return_adjoint X Y p A wrap dualA dualWrap hA hwrap r)
      L ell psi hcop' (cokernelEquiv X A wrap r x) y := by
  have hs : ∀ z, total X A r (((cycleEnd X A wrap r)-1) z) =
      ((returnEnd X A wrap r)-1) (zeroCoordinate X r z) := total_difference X A wrap r
  have he : RationalLatticeDifferenceSquareR9.cokernelMap (Fin (r+1) → X) X
      (shift X A wrap r) (monodromy X A wrap r) (total X A r)
      (zeroCoordinate X r) hs x = cokernelEquiv X A wrap r x := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (difference X A wrap r).range x
    rfl
  rw [←he]
  exact RationalLatticeDifferenceSquareR9.points_square (Fin (r+1) → X) X
    (shift X A wrap r) (monodromy X A wrap r) (total X A r)
    (zeroCoordinate X r) hs m n c d hc hd hcycle hreturn
    (Fin (r+1) → Y) Y (productPair X Y p r) p (insert Y r 0)
    (productPair_insert X Y p r)
    (CyclicOppositeCokernelR8.shift Y dualA dualWrap r)
    (CyclicOppositeCokernelR8.firstReturn Y dualA dualWrap r)
    (shift_adjoint X Y p A wrap dualA dualWrap hA hwrap r)
    (return_adjoint X Y p A wrap dualA dualWrap hA hwrap r)
    L ell psi hcop hcop' x y

end Feit.CyclicLatticeSourcePairingR9
