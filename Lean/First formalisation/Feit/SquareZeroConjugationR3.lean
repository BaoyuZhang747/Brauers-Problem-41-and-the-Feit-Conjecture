import Feit.MatrixWeightTracePairingR2
import Mathlib.Tactic.NoncommRing

/-! Exact first-order conjugation over every commutative coefficient ring.
For a square-zero scalar epsilon, 1+epsilon X is an actual unit with inverse
1-epsilon X. Its conjugation on E is exactly E+epsilon[X,E]. This supplies
the literal first-order matrix identity; no variety or differential API is
assumed, and no Zariski density is concluded. -/

noncomputable section
namespace Feit.SquareZeroConjugationR3

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ε : R) (hε : ε * ε = 0)

include hε

theorem sandwich_zero (X E Y : A) : (ε • X) * E * (ε • Y) = 0 := by
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hε, zero_smul]

/-- The genuine infinitesimal matrix unit, for any algebra and square-zero scalar. -/
def infinitesimalUnit (X : A) : Aˣ where
  val := 1 + ε • X
  inv := 1 - ε • X
  val_inv := by
    have hz : (ε • X) * (ε • X) = 0 := by
      simpa only [mul_one] using sandwich_zero ε hε X 1 X
    calc
      (1 + ε • X) * (1 - ε • X) = 1 - (ε • X) * (ε • X) := by
        generalize ε • X = x
        noncomm_ring
      _ = 1 := by rw [hz, sub_zero]
  inv_val := by
    have hz : (ε • X) * (ε • X) = 0 := by
      simpa only [mul_one] using sandwich_zero ε hε X 1 X
    calc
      (1 - ε • X) * (1 + ε • X) = 1 - (ε • X) * (ε • X) := by
        generalize ε • X = x
        noncomm_ring
      _ = 1 := by rw [hz, sub_zero]

theorem conjugation_first_order (X E : A) :
    (infinitesimalUnit ε hε X).val * E * (infinitesimalUnit ε hε X).inv =
      E + ε • (X * E - E * X) := by
  change (1 + ε • X) * E * (1 - ε • X) = _
  calc
    (1 + ε • X) * E * (1 - ε • X) =
        E + (ε • X) * E - E * (ε • X) - (ε • X) * E * (ε • X) := by
      generalize ε • X = x
      noncomm_ring
    _ = E + ε • (X * E - E * X) := by
      rw [sandwich_zero ε hε, sub_zero, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel

end Feit.SquareZeroConjugationR3
