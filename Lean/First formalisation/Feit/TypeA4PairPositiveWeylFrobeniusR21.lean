import Feit.TypeA4PairArbitraryPointFrobeniusR21
import Feit.TypeA4PairPointRationalityR21
import Feit.TypeA4PairPositiveLiftReflectionWordR20

/-! For the SAME arbitrary order-five point, an actual word in the original
simple reflections preserves the positive A4 pair and cancels field Frobenius.
Its order divides the original split field degree. Finite E8 attachment is separate. -/
noncomputable section
namespace Feit.TypeA4PairPositiveWeylFrobeniusR21
open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20
open TypeA4PairE8ReflectionsR20 TypeA4PairPointFrobeniusR20

theorem linear_power_apply (n : ℕ) (x : glued) :
    (gluedPositiveLift.toIntLinearEquiv ^ n) x =
      (gluedPositiveLift.toEquiv ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (gluedPositiveLift.toIntLinearEquiv ^ n) (gluedPositiveLift x) =
      (gluedPositiveLift.toEquiv ^ n) (gluedPositiveLift x)
    exact ih _

theorem linear_power_value (n : ℕ) (x : glued) :
    ((gluedPositiveLift.toIntLinearEquiv ^ n) x).val =
      (positiveLift.toEquiv ^ n) x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change ((gluedPositiveLift.toIntLinearEquiv ^ n) (gluedPositiveLift x)).val =
      (positiveLift.toEquiv ^ n) (positiveLift x.val)
    exact ih _

theorem linear_four : gluedPositiveLift.toIntLinearEquiv ^ 4 = 1 := by
  apply LinearEquiv.ext
  intro x
  rw [linear_power_apply, gluedPositiveLift_four]
  rfl

theorem exists_positive_lift {K : Type*} [Field K]
    (t : glued →+ Additive Kˣ) (hroot : rootPair.comap glued.subtype ≤ t.ker)
    (horder : addOrderOf t = 5) (p f : ℕ) [Fact p.Prime] [CharP K p]
    (hp : orderOf (p : ZMod 5) = 4) (hf : 4 ∣ f) :
    ∃ w : glued ≃ₗ[ℤ] glued,
      w ∈ Subgroup.closure (Set.range simpleReflection) ∧
      w ^ 4 = 1 ∧ orderOf w ∣ f ∧
      (∀ x : glued, PositivePairRoot x.val → PositivePairRoot (w x).val) ∧
      (∀ x : glued, frobeniusPoint K p t (w x) = t x) ∧
      (frobeniusPoint K p)^[f] t = t := by
  obtain ⟨n, hn, hfix⟩ :=
    TypeA4PairArbitraryPointFrobeniusR21.exists_positiveLift_frobenius_fixed
      t hroot horder p hp
  have hfour : (gluedPositiveLift.toIntLinearEquiv ^ n) ^ 4 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 4, pow_mul, linear_four, one_pow]
  refine ⟨gluedPositiveLift.toIntLinearEquiv ^ n,
    TypeA4PairPositiveLiftReflectionWordR20.gluedPositiveLift_pow_mem n,
    hfour, dvd_trans (orderOf_dvd_of_pow_eq_one hfour) hf, ?_, ?_, ?_⟩
  · intro x hx
    rw [linear_power_value]
    exact positiveLift_power_positive n x.val hx
  · intro x
    rw [linear_power_apply]
    exact hfix x
  · exact TypeA4PairPointRationalityR21.order_five_fixed K p f hp hf t horder

end Feit.TypeA4PairPositiveWeylFrobeniusR21
