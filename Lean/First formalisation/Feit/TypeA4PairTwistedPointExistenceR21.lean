import Feit.TypeA4PairPointTwistedFrobeniusR21
import Feit.ModFiveOrderFourR21
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! One actual order-five point and one positive-lift power satisfy the
manuscript's Frobenius cancellation on the SAME glued lattice. The original
modulo-five order hypothesis supplies both the residue choice and nonzero
five in the coefficient field. The finite E8 torus identification is separate. -/
noncomputable section
namespace Feit.TypeA4PairTwistedPointExistenceR21
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20 TypeADiagonalLatticesR8
open TypeA4PairPositiveLiftR20 TypeA4PairOrderFivePointR20
open TypeA4PairPointFrobeniusR20 TypeA4PairPointTwistedFrobeniusR21

variable (K : Type*) [Field K] [IsSepClosed K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

theorem exists_fixed_point (hp : orderOf (p : ZMod 5) = 4) :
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
          ((t x).toMul : K)) := by
  have hmod : p % 5 = 2 ∨ p % 5 = 3 := ModFiveOrderFourR21.mod_eq_two_or_three p hp
  have hfive : (5 : K) ≠ 0 := by
    intro h
    have hd : p ∣ 5 := (CharP.cast_eq_zero_iff K p 5).mp h
    have hp5 : p = 5 :=
      (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_five).mp hd
    exact (by decide : ¬ ((5 : ℕ) % 5 = 2 ∨ (5 : ℕ) % 5 = 3)) (hp5 ▸ hmod)
  letI : NeZero (5 : K) := ⟨hfive⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 5
  let ζ : Kˣ := (hz.isUnit (by decide : (5 : ℕ) ≠ 0)).unit
  have hζ : IsPrimitiveRoot ζ 5 := hz.isUnit_unit (by decide : (5 : ℕ) ≠ 0)
  obtain ⟨n, hn, hfix⟩ := exists_positiveLift_frobenius_fixed K p hζ hmod
  exact ⟨point hζ, n, hn, point_order hζ, annihilated_roots hζ,
    point_positiveLift_unit_power hζ, hfix⟩

end Feit.TypeA4PairTwistedPointExistenceR21
