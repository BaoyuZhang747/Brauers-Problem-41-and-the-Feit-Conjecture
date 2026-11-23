import Feit.CyclicRationalDifferenceR8

/-! The arithmetic pairing square for cyclic products. The dual shift runs
in the opposite direction, as forced by the actual adjoint equations. The
inverse formula uses constructed rational difference inverses. Recognition
of geometric tori and their root data is a separate obligation. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CyclicBilinearPairingR8
open CyclicLatticeCokernelR8 CyclicRationalDifferenceR8
variable (K M N : Type*) [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]
variable (pair : M →ₗ[K] N →ₗ[K] K)

def productPair (r : ℕ) (x : Fin (r+1) → M) (y : Fin (r+1) → N) : K :=
  ∑ i, pair (x i) (y i)

theorem productPair_insert_right (r : ℕ) (x : Fin (r+1) → M)
    (i : Fin (r+1)) (y : N) :
    productPair K M N pair r x (insert N r i y)=pair (x i) y := by
  simp [productPair, CyclicLatticeCokernelR8.insert, Pi.single_apply, apply_ite]

theorem productPair_insert_left (r : ℕ) (x : M) (i : Fin (r+1))
    (y : Fin (r+1) → N) :
    productPair K M N pair r (insert M r i x) y=pair x (y i) := by
  simp [productPair, CyclicLatticeCokernelR8.insert, Pi.single_apply, apply_ite, ite_apply]

variable (A : ℕ → Module.End K M) (wrap : Module.End K M)
  (dualA : ℕ → Module.End K N) (dualWrap : Module.End K N)

/-- The literal opposite cyclic pullback, including the length-one case. -/
def dualShift (r : ℕ) : Module.End K (Fin (r+1) → N) where
  toFun y := Fin.cases (dualWrap (y (Fin.last r)))
    (fun i => dualA i.val (y i.castSucc))
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' c y := by ext i; cases i using Fin.cases <;> simp

@[simp] theorem dualShift_zero (r : ℕ) (y : Fin (r+1) → N) :
    dualShift K N dualA dualWrap r y 0=dualWrap (y (Fin.last r)) := rfl

@[simp] theorem dualShift_succ (r : ℕ) (y : Fin (r+1) → N) (i : Fin r) :
    dualShift K N dualA dualWrap r y i.succ=dualA i.val (y i.castSucc) := rfl

variable (hA : ∀i x y, pair (A i x) y=pair x (dualA i y))
  (hwrap : ∀x y, pair (wrap x) y=pair x (dualWrap y))

include hA hwrap in
theorem opposite_shift_pairing (r : ℕ) (x : Fin (r+1) → M)
    (y : Fin (r+1) → N) :
    productPair K M N pair r (shiftLinear K M A wrap r x) y=
      productPair K M N pair r x (dualShift K N dualA dualWrap r y) := by
  change (∑ i, pair (shift M (fun j => (A j).toAddMonoidHom)
    wrap.toAddMonoidHom r x i) (y i))=_
  unfold productPair
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [shift_castSucc, shift_last, dualShift_zero, dualShift_succ]
  change (∑ i : Fin r, pair (A i.val (x i.succ)) (y i.castSucc))+
    pair (wrap (x 0)) (y (Fin.last r))=
    pair (x 0) (dualWrap (y (Fin.last r)))+
    ∑ i : Fin r, pair (x i.succ) (dualA i.val (y i.castSucc))
  simp only [hA,hwrap]
  exact add_comm (∑ i : Fin r, pair (x i.succ) (dualA i.val (y i.castSucc)))
    (pair (x 0) (dualWrap (y (Fin.last r))))

def dualPrefix : ℕ → Module.End K N
  | 0 => 1
  | r+1 => dualA r * dualPrefix r

include hA in
theorem prefix_pairing (r : ℕ) (x : M) (y : N) :
    pair (prefixLinear K M A r x) y=pair x (dualPrefix K N dualA r y) := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    change pair (prefixLinear K M A r (A r x)) y=
      pair x (dualA r (dualPrefix K N dualA r y))
    rw [ih, hA]

include hA in
theorem total_pairing (r : ℕ) (x : Fin (r+1) → M) (y : N) :
    pair (total M (fun i => (A i).toAddMonoidHom) r x) y=
      productPair K M N pair r x (fun i => dualPrefix K N dualA i.val y) := by
  change pair (∑ i, pullPrefix M (fun j => (A j).toAddMonoidHom) i.val (x i)) y=_
  let evalLeft : M →+ K :=
    { toFun := fun z => pair z y
      map_zero' := by simp
      map_add' := by intros; simp }
  have hsum := map_sum evalLeft
    (fun i : Fin (r+1) => pullPrefix M (fun j => (A j).toAddMonoidHom) i.val (x i))
    Finset.univ
  change pair (∑ i, pullPrefix M (fun j => (A j).toAddMonoidHom) i.val (x i)) y=
    ∑ i, pair (pullPrefix M (fun j => (A j).toAddMonoidHom) i.val (x i)) y at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←prefixLinear_apply K M A]
  exact prefix_pairing K M N pair A dualA hA i.val (x i) y

variable (r m n : ℕ) (c d : K) (hc : c≠1) (hd : d≠1)
  (hcycle : (shiftLinear K M A wrap r)^m=c • (1 : Module.End K (Fin (r+1)→M)))
  (hreturn : (monodromyLinear K M A wrap r)^n=d • (1 : Module.End K M))

/-- The pairing identity used before reducing rational values modulo integers. -/
theorem inverse_pairing (x : Fin (r+1) → M) (y : N) :
    productPair K M N pair r
      ((ScalarPeriodDifferenceR8.differenceEquiv K (Fin (r+1)→M)
        (shiftLinear K M A wrap r) m c hc hcycle).symm x)
      (insert N r 0 y)=
    pair ((ScalarPeriodDifferenceR8.differenceEquiv K M
      (monodromyLinear K M A wrap r) n d hd hreturn).symm
      (total M (fun i => (A i).toAddMonoidHom) r x)) y := by
  rw [productPair_insert_right]
  rw [inverse_first K M A wrap r m n c d hc hd hcycle hreturn]

/-- Any fixed evaluation of the equal pairing values preserves this square. -/
theorem evaluated_inverse_pairing {P : Type*} (evaluate : K → P)
    (x : Fin (r+1) → M) (y : N) :
    evaluate (productPair K M N pair r
      ((ScalarPeriodDifferenceR8.differenceEquiv K (Fin (r+1)→M)
        (shiftLinear K M A wrap r) m c hc hcycle).symm x)
      (insert N r 0 y))=
    evaluate (pair ((ScalarPeriodDifferenceR8.differenceEquiv K M
      (monodromyLinear K M A wrap r) n d hd hreturn).symm
      (total M (fun i => (A i).toAddMonoidHom) r x)) y) :=
  congrArg evaluate (inverse_pairing K M N pair A wrap r m n c d hc hd
    hcycle hreturn x y)

end Feit.CyclicBilinearPairingR8
