import Feit.TypeA4PairOrderFivePointR20
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Existence of the actual order-five point over a separably closed field in
which five is nonzero. The primitive root is constructed by the existing
cyclotomic theorem; identification with the original algebraic group is separate. -/
noncomputable section
namespace Feit.TypeA4PairOrderFiveExistenceR20
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20 TypeADiagonalLatticesR8
open TypeA4PairPositiveLiftR20 TypeA4PairOrderFivePointR20

variable (K : Type*) [Field K] [IsSepClosed K] [NeZero (5 : K)]

/-- An actual torus point exists, with the exact original A4+A4 annihilated
root set and the proved positive-lift power action. -/
theorem exists_point :
    ∃ t : glued →+ Additive Kˣ, addOrderOf t = 5 ∧
      (∀ x : glued, ((t x).toMul = 1 ∧ pairForm x.val x.val = 2) ↔
        (∃ i j : Fin 5, i ≠ j ∧ x.val = (root (Fin 5) i j, 0)) ∨
          (∃ i j : Fin 5, i ≠ j ∧ x.val = (0, root (Fin 5) i j))) ∧
      (∀ (n : ℕ) (x : glued),
        (t ((gluedPositiveLift.toEquiv ^ n) x)).toMul = (t x).toMul ^ (2 ^ n)) := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 5
  let ζ : Kˣ := (hz.isUnit (by decide : (5 : ℕ) ≠ 0)).unit
  have hζ : IsPrimitiveRoot ζ 5 := hz.isUnit_unit (by decide : (5 : ℕ) ≠ 0)
  refine ⟨point hζ, point_order hζ, ?_, ?_⟩
  · exact annihilated_roots hζ
  · exact point_positiveLift_unit_power hζ

end Feit.TypeA4PairOrderFiveExistenceR20
