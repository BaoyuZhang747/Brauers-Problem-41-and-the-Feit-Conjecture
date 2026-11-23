import Feit.FiniteTorusNormR3

/-! The constructed fixed-torus norms satisfy the genuine tower law.
The corresponding character inflation maps are coherent. All index changes
are the literal equalities of the fixed-subgroup exponents. -/

noncomputable section
namespace Feit.FiniteTorusNormTowerR3
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

variable {T : Type*} [CommGroup T]

theorem normProduct_add (φ : MulAut T) (a b : ℕ) (x : T) :
    normProduct φ (a+b) x = normProduct φ a x * (φ ^ a) (normProduct φ b x) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, normProduct_succ, ih, normProduct_succ, map_mul, mul_assoc]
    rw [pow_add, MulAut.mul_apply]

theorem normProduct_tower (φ : MulAut T) (s t : ℕ) (x : T) :
    normProduct φ s (normProduct (φ ^ s) t x) = normProduct φ (s*t) x := by
  induction t with
  | zero => simp [normProduct]
  | succ t ih =>
    rw [normProduct_succ, normProduct_mul, ih, Nat.mul_succ, normProduct_add]
    have hc : Commute φ ((φ ^ s) ^ t) := ((Commute.refl φ).pow_right s).pow_right t
    rw [normProduct_commute φ ((φ ^ s) ^ t) hc, ← pow_mul]

def fixedTorusCongr (φ : MulAut T) {a b : ℕ} (h : a = b) :
    fixedTorus φ a ≃* fixedTorus φ b :=
  MulEquiv.subgroupCongr (congrArg (fixedTorus φ) h)

@[simp] theorem fixedTorusCongr_val (φ : MulAut T) {a b : ℕ} (h : a = b)
    (x : fixedTorus φ a) : (fixedTorusCongr φ h x).val = x.val := rfl

theorem norm_one (φ : MulAut T) (r : ℕ) :
    norm φ r 1 = (fixedTorusCongr φ (Nat.mul_one r)).toMonoidHom := by
  ext x
  change normProduct (φ ^ r) 1 x.val = x.val
  simp [normProduct]

theorem norm_tower (φ : MulAut T) (r s t : ℕ) :
    (norm φ r s).comp (norm φ (r*s) t) =
      (norm φ r (s*t)).comp (fixedTorusCongr φ (Nat.mul_assoc r s t)).toMonoidHom := by
  ext x
  change normProduct (φ ^ r) s (normProduct (φ ^ (r*s)) t x.val) =
    normProduct (φ ^ r) (s*t) x.val
  rw [pow_mul]
  exact normProduct_tower (φ ^ r) s t x.val

variable {C : Type*} [CommGroup C]

theorem inflate_one (φ : MulAut T) (r : ℕ) (χ : fixedTorus φ r →* C) :
    inflate φ r 1 χ = χ.comp (fixedTorusCongr φ (Nat.mul_one r)).toMonoidHom := by
  unfold inflate
  rw [norm_one]

theorem inflate_tower (φ : MulAut T) (r s t : ℕ) (χ : fixedTorus φ r →* C) :
    inflate φ (r*s) t (inflate φ r s χ) =
      (inflate φ r (s*t) χ).comp (fixedTorusCongr φ (Nat.mul_assoc r s t)).toMonoidHom := by
  unfold inflate
  rw [MonoidHom.comp_assoc, norm_tower, MonoidHom.comp_assoc]

end Feit.FiniteTorusNormTowerR3
