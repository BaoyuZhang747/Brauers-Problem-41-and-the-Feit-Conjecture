import Feit.TypeA4PairTwistedPointExistenceR21
import Mathlib.Logic.Function.Iterate

/-! Rationality over p^f of the SAME constructed order-five point when four
divides f. The action is the iterate of the actual field Frobenius on torus
points. No identification with the original finite E8 torus is asserted. -/
noncomputable section
namespace Feit.TypeA4PairPointRationalityR21
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20 TypeADiagonalLatticesR8
open TypeA4PairPositiveLiftR20 TypeA4PairPointFrobeniusR20

theorem power_mod_five (p f : ℕ) (hp : orderOf (p : ZMod 5) = 4)
    (hf : 4 ∣ f) : p ^ f % 5 = 1 := by
  have hpow : (p : ZMod 5) ^ f = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by simpa only [hp] using hf)
  have hcast : ((p ^ f : ℕ) : ZMod 5) = 1 := by
    simpa only [Nat.cast_pow] using hpow
  have hone : (1 : ZMod 5).val = 1 := by decide
  simpa only [ZMod.val_natCast, hone] using congrArg ZMod.val hcast

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem frobeniusPoint_iterate (f : ℕ) (t : glued →+ Additive Kˣ) :
    (frobeniusPoint K p)^[f] t = (p ^ f) • t := by
  induction f with
  | zero =>
    apply AddMonoidHom.ext
    intro x
    change t x = (1 : ℕ) • t x
    exact (one_nsmul (t x)).symm
  | succ f ih =>
    rw [Function.iterate_succ_apply', frobeniusPoint_eq_nsmul, ih]
    apply AddMonoidHom.ext
    intro x
    change p • ((p ^ f) • t x) = (p ^ (f + 1)) • t x
    rw [← mul_smul, pow_succ']

theorem frobeniusPoint_iterate_field_value (f : ℕ)
    (t : glued →+ Additive Kˣ) (x : glued) :
    (((frobeniusPoint K p)^[f] t x).toMul : K) =
      (frobenius K p)^[f] ((t x).toMul : K) := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply', frobeniusPoint_field_value, ih,
      Function.iterate_succ_apply']

theorem order_five_fixed (f : ℕ) (hp : orderOf (p : ZMod 5) = 4)
    (hf : 4 ∣ f) (t : glued →+ Additive Kˣ) (ht : addOrderOf t = 5) :
    (frobeniusPoint K p)^[f] t = t := by
  rw [frobeniusPoint_iterate]
  have h := mod_addOrderOf_nsmul t (p ^ f)
  rw [ht, power_mod_five p f hp hf, one_nsmul] at h
  exact h.symm

variable [IsSepClosed K]

/-- One point and one twist exponent retain all prior conclusions and are
also fixed by the actual f-fold field Frobenius in the split branch. -/
theorem exists_rational_fixed_point (f : ℕ)
    (hp : orderOf (p : ZMod 5) = 4) (hf : 4 ∣ f) :
    ∃ t : glued →+ Additive Kˣ, ∃ n : ℕ,
      (n = 1 ∨ n = 3) ∧ addOrderOf t = 5 ∧
      (∀ x : glued, ((t x).toMul = 1 ∧ pairForm x.val x.val = 2) ↔
        (∃ i j : Fin 5, i ≠ j ∧ x.val = (root (Fin 5) i j, 0)) ∨
          (∃ i j : Fin 5, i ≠ j ∧ x.val = (0, root (Fin 5) i j))) ∧
      (∀ (m : ℕ) (x : glued),
        (t ((gluedPositiveLift.toEquiv ^ m) x)).toMul = (t x).toMul ^ (2 ^ m)) ∧
      (∀ x : glued,
        frobeniusPoint K p t ((gluedPositiveLift.toEquiv ^ n) x) = t x ∧
        frobenius K p ((t ((gluedPositiveLift.toEquiv ^ n) x)).toMul : K) =
          ((t x).toMul : K)) ∧
      (frobeniusPoint K p)^[f] t = t ∧
      (∀ x : glued, (frobenius K p)^[f] ((t x).toMul : K) = ((t x).toMul : K)) := by
  obtain ⟨t, n, hn, ht, hroots, hpowers, htwist⟩ :=
    TypeA4PairTwistedPointExistenceR21.exists_fixed_point K p hp
  have hfixed := order_five_fixed K p f hp hf t ht
  refine ⟨t, n, hn, ht, hroots, hpowers, htwist, hfixed, ?_⟩
  intro x
  rw [← frobeniusPoint_iterate_field_value K p f t x, hfixed]

end Feit.TypeA4PairPointRationalityR21
