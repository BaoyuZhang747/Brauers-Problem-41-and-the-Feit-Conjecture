import Feit.TypeA4PairQuarterTurnR20
import Mathlib.GroupTheory.OrderOfElement

/-! Exact order four is witnessed by an actual root in the glued lattice.
No nonzero lattice element or order assertion is supplied as a hypothesis. -/
noncomputable section
namespace Feit.TypeA4PairQuarterTurnOrderR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20

def rootWitness : glued :=
  ⟨(rootInclusion (coroot (Fin 5) 0 1), 0), by
    apply (mem_glued _).mpr
    simp only [discriminant_rootInclusion, map_zero, mul_zero]⟩

theorem rootWitness_pair :
    pairing (Fin 5) rootWitness.val.1 (coroot (Fin 5) 0 1) = 2 := by
  change pairing (Fin 5) (root (Fin 5) 0 1) (coroot (Fin 5) 0 1) = 2
  exact pairing_root_self (Fin 5) 0 1 (by decide)

theorem gluedQuarterTurn_square_ne_one :
    gluedQuarterTurn.toEquiv ^ 2 ≠ 1 := by
  intro h
  have hv := congrArg (fun e : Equiv.Perm glued => e rootWitness) h
  change gluedQuarterTurn (gluedQuarterTurn rootWitness) = rootWitness at hv
  rw [gluedQuarterTurn_twice] at hv
  have hp := congrArg
    (fun x : glued => pairing (Fin 5) x.val.1 (coroot (Fin 5) 0 1)) hv
  change pairing (Fin 5) (-rootWitness.val.1) (coroot (Fin 5) 0 1) =
    pairing (Fin 5) rootWitness.val.1 (coroot (Fin 5) 0 1) at hp
  rw [map_neg, AddMonoidHom.neg_apply, rootWitness_pair] at hp
  norm_num at hp

theorem gluedQuarterTurn_order : orderOf gluedQuarterTurn.toEquiv = 4 := by
  have h : orderOf gluedQuarterTurn.toEquiv = (2 : ℕ) ^ (1 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using gluedQuarterTurn_square_ne_one)
      (by simpa using gluedQuarterTurn_four)
  simpa using h

end Feit.TypeA4PairQuarterTurnOrderR20
