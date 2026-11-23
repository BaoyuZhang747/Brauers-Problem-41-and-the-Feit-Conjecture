import Feit.SkewLeviAction
import Feit.SkewLeviActionRotation

/-!
# The actual ambient action of the nonsplit cyclic extension

The action is on all tuples of group points. Its subgroup coordinates are
literal conjugates inside B, and the generator is the checked rotation.
The finite quotient's actual generator power is retained. No inverse
Frobenius, algebraic-group assertion or variety comparison is assumed.
-/

noncomputable section
namespace Feit.SkewFixedPointAction.Data

open SkewFixedPoints CyclicQuotientActionExtension SkewLeviActionRotation

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)

theorem powerElement_conjugation :
    conjugationAction H a (powerElement H a) = powerElement H a := by
  apply Subtype.ext
  change a * a ^ orderOf (QuotientGroup.mk' H a) * a⁻¹ =
    a ^ orderOf (QuotientGroup.mk' H a)
  rw [← pow_succ', pow_succ, mul_inv_cancel_right]

theorem powerElement_conjugation_pow (n : ℕ) :
    (conjugationAction H a ^ n) (powerElement H a) = powerElement H a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (conjugationAction H a ^ n) (conjugationAction H a (powerElement H a)) = _
    rw [powerElement_conjugation (H := H) (a := a), ih]

/-- The source D(h)_j, on the entire product, is an actual automorphism. -/
def ambientK : H →* MulAut (Fin (r + 1) → X) where
  toFun h :=
    { toFun x i := D.K ((conjugationAction H a ^ i.val) h) (x i)
      invFun x i := (D.K ((conjugationAction H a ^ i.val) h)).symm (x i)
      left_inv x := by funext i; exact (D.K _).symm_apply_apply _
      right_inv x := by funext i; exact (D.K _).apply_symm_apply _
      map_mul' x y := by funext i; exact (D.K _).map_mul _ _ }
  map_one' := by ext x i; simp
  map_mul' h k := by ext x i; simp

@[simp] theorem ambientK_apply (h : H) (x : Fin (r + 1) → X) (i : Fin (r + 1)) :
    D.ambientK h x i = D.K ((conjugationAction H a ^ i.val) h) (x i) := rfl

theorem ambientK_source_coordinate (h : H) (x : Fin (r + 1) → X) (i : Fin (r + 1)) :
    D.ambientK h x i = D.K (conjugationAction H (a ^ i.val) h) (x i) := by
  rw [ambientK_apply, map_pow]

include D in
theorem conjugation_power_eq_inner (h : H) :
    (conjugationAction H a ^ (r + 1)) h =
      powerElement H a * h * (powerElement H a)⁻¹ := by
  rw [← map_pow]
  apply Subtype.ext
  change a ^ (r + 1) * h.val * (a ^ (r + 1))⁻¹ =
    a ^ orderOf (QuotientGroup.mk' H a) * h.val *
      (a ^ orderOf (QuotientGroup.mk' H a))⁻¹
  rw [D.order_eq]

theorem rotation_wrap_intertwines (h : H) (x : X) :
    D.sigma (D.K h x) =
      D.K ((conjugationAction H a ^ (r + 1)) h) (D.sigma x) := by
  rw [D.conjugation_power_eq_inner, map_mul, map_mul, map_inv]
  change D.sigma (D.K h x) =
    D.sigma (D.K h (D.sigma.symm (D.sigma x)))
  rw [D.sigma.symm_apply_apply]

/-- The source's full ambient conjugation identity, derived coordinatewise. -/
theorem rotation_intertwines (h : H) (x : Fin (r + 1) → X) :
    rotation r D.sigma (D.ambientK h x) =
      D.ambientK (conjugationAction H a h) (rotation r D.sigma x) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [rotation_last, ambientK_apply, Fin.val_last, Fin.val_zero, pow_zero,
      MulAut.one_apply]
    have he := D.rotation_wrap_intertwines h (x 0)
    rw [pow_succ] at he
    exact he
  | cast i =>
    simp only [rotation_castSucc, ambientK_apply, Fin.val_succ, Fin.val_castSucc, pow_succ]
    rfl

theorem ambient_generator_conjugation :
    D.ambientK.comp (conjugationAction H a).toMonoidHom =
      (MulAut.conj (rotation r D.sigma)).toMonoidHom.comp D.ambientK := by
  apply MonoidHom.ext
  intro h
  apply MulEquiv.ext
  intro x
  change D.ambientK (conjugationAction H a h) x =
    rotation r D.sigma (D.ambientK h ((rotation r D.sigma).symm x))
  rw [D.rotation_intertwines, (rotation r D.sigma).apply_symm_apply]

/-- The ambient power relation is the actual element a^(r+1) in H. -/
theorem ambient_generator_power :
    rotation r D.sigma ^ orderOf (QuotientGroup.mk' H a) =
      D.ambientK (powerElement H a) := by
  ext x i
  rw [D.order_eq, rotation_power, D.ambientK_apply,
    powerElement_conjugation_pow (H := H) (a := a)]

/-- The whole B action on all tuples, constructed using the nonsplit relation. -/
def ambientAction : B →* MulAut (Fin (r + 1) → X) :=
  extend H a D.ambientK (rotation r D.sigma) D.ambient_generator_conjugation
    D.generates D.ambient_generator_power

@[simp] theorem ambientAction_subgroup (h : H) : D.ambientAction h = D.ambientK h :=
  extend_subgroup H a D.ambientK (rotation r D.sigma) D.ambient_generator_conjugation
    D.generates D.ambient_generator_power h

@[simp] theorem ambientAction_generator : D.ambientAction a = rotation r D.sigma :=
  extend_generator H a D.ambientK (rotation r D.sigma) D.ambient_generator_conjugation
    D.generates D.ambient_generator_power

theorem ambientAction_power :
    D.ambientAction a ^ (r + 1) = D.ambientAction (powerElement H a) := by
  rw [D.ambientAction_generator, D.ambientAction_subgroup]
  simpa only [D.order_eq] using D.ambient_generator_power

end Feit.SkewFixedPointAction.Data
