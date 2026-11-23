import Feit.TypeA4PairKernelRootsR20
import Feit.TypeA4PairPositiveLiftR20
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! A concrete units-valued point of the SAME glued-lattice torus. A primitive
fifth-root unit gives the residue character by the proved cyclic equivalence;
its injectivity and exact annihilated root set are conclusions. Existence of
that root in the chosen field and identification with an algebraic-group torus
are separate from this construction. -/
noncomputable section
namespace Feit.TypeA4PairOrderFivePointR20
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20 TypeA4PairKernelRootsR20
open TypeADiagonalLatticesR8 TypeA4PairQuarterTurnR20
open TypeA4PairQuotientQuarterTurnR20 TypeA4PairPositiveLiftR20

variable {K : Type*} [Field K] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ 5)

/-- The actual primitive-root map; no injective character is supplied. -/
def residueRootMap : ZMod 5 →+ Additive Kˣ :=
  (Subgroup.zpowers ζ).subtype.toAdditive.comp
    hζ.zmodEquivZPowers.toAddMonoidHom

theorem residueRootMap_injective : Function.Injective (residueRootMap hζ) := by
  intro a b h
  apply hζ.zmodEquivZPowers.injective
  apply Additive.toMul.injective
  apply Subtype.ext
  exact congrArg Additive.toMul h

/-- An actual point of the character-lattice torus with values in K units. -/
def point : glued →+ Additive Kˣ :=
  (residueRootMap hζ).comp rootResidue

theorem point_eq_zero_iff (x : glued) :
    point hζ x = 0 ↔ rootResidue x = 0 := by
  change residueRootMap hζ (rootResidue x) = 0 ↔ _
  rw [← map_zero (residueRootMap hζ), (residueRootMap_injective hζ).eq_iff]

theorem point_unit_eq_one_iff (x : glued) :
    (point hζ x).toMul = 1 ↔ rootResidue x = 0 :=
  point_eq_zero_iff hζ x

theorem point_five_nsmul : (5 : ℕ) • point hζ = 0 := by
  apply AddMonoidHom.ext
  intro x
  change (5 : ℕ) • residueRootMap hζ (rootResidue x) = 0
  rw [← map_nsmul]
  have hz : (5 : ℕ) • rootResidue x = 0 := by
    rw [nsmul_eq_mul]
    change ((5 : ℕ) : ZMod 5) * rootResidue x = 0
    rw [ZMod.natCast_self, zero_mul]
  rw [hz, map_zero]

theorem point_ne_zero : point hζ ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := rootResidue_surjective 1
  have hz : point hζ x = 0 := congrArg (fun t : glued →+ Additive Kˣ => t x) h
  have h10 : (1 : ZMod 5) = 0 := hx.symm.trans ((point_eq_zero_iff hζ x).mp hz)
  exact (by decide : (1 : ZMod 5) ≠ 0) h10

theorem point_order : addOrderOf (point hζ) = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact addOrderOf_eq_prime (point_five_nsmul hζ) (point_ne_zero hζ)

/-- The annihilated norm-two roots are exactly the two original A4 root sets. -/
theorem annihilated_roots (x : glued) :
    ((point hζ x).toMul = 1 ∧ pairForm x.val x.val = 2) ↔
      (∃ i j : Fin 5, i ≠ j ∧ x.val = (root (Fin 5) i j, 0)) ∨
        (∃ i j : Fin 5, i ≠ j ∧ x.val = (0, root (Fin 5) i j)) := by
  rw [point_unit_eq_one_iff]
  exact kernel_norm_two_iff x

/-- Pullback by the original quarter-turn squares the actual torus point. -/
theorem point_quarterTurn (x : glued) :
    point hζ (gluedQuarterTurn x) = (2 : ℕ) • point hζ x := by
  have h := congrArg coordinate (quotientQuarterTurn_mk x)
  rw [quotientQuarterTurn_coordinate, coordinate_mk, coordinate_mk] at h
  change 2 * rootResidue x = rootResidue (gluedQuarterTurn x) at h
  change residueRootMap hζ (rootResidue (gluedQuarterTurn x)) = _
  rw [← h, two_mul, map_add]
  exact (two_nsmul (point hζ x)).symm

/-- The positive lift has the same power action, using its proved quotient law. -/
theorem point_positiveLift (x : glued) :
    point hζ (gluedPositiveLift x) = (2 : ℕ) • point hζ x := by
  have h := positiveLift_quotient_coordinate x
  change rootResidue (gluedPositiveLift x) = 2 * rootResidue x at h
  change residueRootMap hζ (rootResidue (gluedPositiveLift x)) = _
  rw [h, two_mul, map_add]
  exact (two_nsmul (point hζ x)).symm

theorem point_quarterTurn_power (n : ℕ) (x : glued) :
    point hζ ((gluedQuarterTurn.toEquiv ^ n) x) = (2 ^ n : ℕ) • point hζ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change point hζ ((gluedQuarterTurn.toEquiv ^ n) (gluedQuarterTurn x)) = _
    rw [ih, point_quarterTurn, pow_succ, mul_smul]

theorem point_positiveLift_power (n : ℕ) (x : glued) :
    point hζ ((gluedPositiveLift.toEquiv ^ n) x) = (2 ^ n : ℕ) • point hζ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change point hζ ((gluedPositiveLift.toEquiv ^ n) (gluedPositiveLift x)) = _
    rw [ih, point_positiveLift, pow_succ, mul_smul]

theorem point_positiveLift_unit_power (n : ℕ) (x : glued) :
    (point hζ ((gluedPositiveLift.toEquiv ^ n) x)).toMul =
      (point hζ x).toMul ^ (2 ^ n) := by
  rw [point_positiveLift_power]
  rfl

end Feit.TypeA4PairOrderFivePointR20
