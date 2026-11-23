import Feit.TypeA4PairPointFrobeniusR20
import Feit.ModFiveOrderFourR21

/-! The positive-lift action is derived for an arbitrary point annihilating
the SAME root-pair lattice. Its original order-five hypothesis then gives
Frobenius cancellation, without replacing it by a chosen primitive-root point.
Identification with the original finite E8 torus remains separate. -/
noncomputable section
namespace Feit.TypeA4PairArbitraryPointFrobeniusR21
open TypeA4PairGlueLatticeR20 TypeA4PairKernelRootsR20
open TypeA4PairPositiveLiftR20 TypeA4PairPointFrobeniusR20

variable {K : Type*} [Field K] (t : glued →+ Additive Kˣ)
  (hroot : rootPair.comap glued.subtype ≤ t.ker)

include hroot

theorem positiveLift_apply (x : glued) :
    t (gluedPositiveLift x) = (2 : ℕ) • t x := by
  have hu := positiveLift_quotient_coordinate x
  change rootResidue (gluedPositiveLift x) = 2 * rootResidue x at hu
  have hz : rootResidue (gluedPositiveLift x - (2 : ℕ) • x) = 0 := by
    rw [map_sub, map_nsmul, hu, nsmul_eq_mul]
    exact sub_self _
  have hker : rootResidue.ker ≤ t.ker := by
    rw [rootResidue_kernel]
    exact hroot
  have ht : t (gluedPositiveLift x - (2 : ℕ) • x) = 0 := hker hz
  rw [map_sub, map_nsmul] at ht
  exact sub_eq_zero.mp ht

theorem positiveLift_power (n : ℕ) (x : glued) :
    t ((gluedPositiveLift.toEquiv ^ n) x) = (2 ^ n : ℕ) • t x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change t ((gluedPositiveLift.toEquiv ^ n) (gluedPositiveLift x)) = _
    rw [ih, positiveLift_apply t hroot, pow_succ, mul_smul]

theorem scalar_cancel (horder : addOrderOf t = 5) (p n : ℕ)
    (hmod : (p * 2 ^ n) % 5 = 1) (x : glued) :
    p • t ((gluedPositiveLift.toEquiv ^ n) x) = t x := by
  rw [positiveLift_power t hroot, ← mul_smul]
  have h := mod_addOrderOf_nsmul t (p * 2 ^ n)
  rw [horder, hmod, one_nsmul] at h
  exact (congrArg (fun a : glued →+ Additive Kˣ => a x) h).symm

theorem exists_positiveLift_frobenius_fixed (horder : addOrderOf t = 5)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧ ∀ x : glued,
      frobeniusPoint K p t ((gluedPositiveLift.toEquiv ^ n) x) = t x := by
  rcases ModFiveOrderFourR21.mod_eq_two_or_three p hp with hp | hp
  · refine ⟨3, Or.inr rfl, ?_⟩
    intro x
    rw [frobeniusPoint_apply]
    exact scalar_cancel t hroot horder p 3 (by norm_num [Nat.mul_mod, hp]) x
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro x
    rw [frobeniusPoint_apply]
    exact scalar_cancel t hroot horder p 1 (by norm_num [Nat.mul_mod, hp]) x

end Feit.TypeA4PairArbitraryPointFrobeniusR21
