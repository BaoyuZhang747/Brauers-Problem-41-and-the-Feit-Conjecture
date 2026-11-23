import Feit.OrdinaryGradedStabilizerImageR6
import Feit.OrdinaryUnequalLengthsR6

/-! Exact determinant images of the actual graded-data stabilizers for both
source families. Uniform lengths are k*(a-i); unequal lengths are the literal
row sums k*((a-i)+(b-i)). The shortest string is k, including unequal k=1.
The image is derived as kth powers and its finite-field index as gcd(k,q-eps).
This does not identify the larger U1/eta stabilizer or assume a pair count.
Sources: uniform_staircases.tex 116--139; unequal_staircases.tex 94--109,
167--185. -/

noncomputable section
namespace Feit.OrdinarySourceGradedImagesR6
open CenteredUnipotentCharacterValuesR2
open CenteredCentralizerIndexR3 (staircase_injective staircase_positive)
open OrdinaryGradedStabilizerImageR6 CenteredUnitaryScalarCentralizerR3

section Linear
variable (K : Type*) [Field K]

theorem linear_uniform_image (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    (linearDeterminant K (uniformLengths k a)).range =
      (powMonoidHom k : Kˣ →* Kˣ).range := by
  exact linear_scaled_image K (fun i : Fin a => a - i.val) k
    (staircase_injective k a hk) (staircase_positive k a hk)
    ⟨a - 1, by omega⟩ (by dsimp; omega)

theorem linear_unequal_image (k a b : ℕ) (hk : 0 < k) (hab : b < a) :
    (linearDeterminant K (OrdinaryUnequalLengthsR6.lengths k a b)).range =
      (powMonoidHom k : Kˣ →* Kˣ).range := by
  exact linear_scaled_image K (fun i : Fin a => (a - i.val) + (b - i.val)) k
    (OrdinaryUnequalLengthsR6.lengths_injective k a b hk)
    (OrdinaryUnequalLengthsR6.lengths_pos k a b hk)
    ⟨a - 1, by omega⟩ (by dsimp; omega)

variable [Finite K]

theorem linear_uniform_index (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    (linearDeterminant K (uniformLengths k a)).range.index = Nat.gcd k (Nat.card K - 1) := by
  rw [linear_uniform_image K k a hk ha]
  exact FiniteFieldPowerIndexR3.units_power_index K k

theorem linear_unequal_index (k a b : ℕ) (hk : 0 < k) (hab : b < a) :
    (linearDeterminant K (OrdinaryUnequalLengthsR6.lengths k a b)).range.index =
      Nat.gcd k (Nat.card K - 1) := by
  rw [linear_unequal_image K k a b hk hab]
  exact FiniteFieldPowerIndexR3.units_power_index K k

end Linear

section Unitary
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

theorem unitary_uniform_image (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    (unitaryDeterminant F K hquad (uniformLengths k a)).range =
      (powMonoidHom k : normOneUnits F K hquad →* normOneUnits F K hquad).range := by
  exact unitary_scaled_image F K hquad (fun i : Fin a => a - i.val) k
    (staircase_injective k a hk) (staircase_positive k a hk)
    ⟨a - 1, by omega⟩ (by dsimp; omega)

theorem unitary_unequal_image (k a b : ℕ) (hk : 0 < k) (hab : b < a) :
    (unitaryDeterminant F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).range =
      (powMonoidHom k : normOneUnits F K hquad →* normOneUnits F K hquad).range := by
  exact unitary_scaled_image F K hquad (fun i : Fin a => (a - i.val) + (b - i.val)) k
    (OrdinaryUnequalLengthsR6.lengths_injective k a b hk)
    (OrdinaryUnequalLengthsR6.lengths_pos k a b hk)
    ⟨a - 1, by omega⟩ (by dsimp; omega)

theorem unitary_uniform_index (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    (unitaryDeterminant F K hquad (uniformLengths k a)).range.index =
      Nat.gcd k (Nat.card F + 1) := by
  rw [unitary_uniform_image F K hquad k a hk ha]
  exact FiniteFieldPowerIndexR3.normOneUnits_power_index F K hquad k

theorem unitary_unequal_index (k a b : ℕ) (hk : 0 < k) (hab : b < a) :
    (unitaryDeterminant F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).range.index =
      Nat.gcd k (Nat.card F + 1) := by
  rw [unitary_unequal_image F K hquad k a b hk hab]
  exact FiniteFieldPowerIndexR3.normOneUnits_power_index F K hquad k

end Unitary
end Feit.OrdinarySourceGradedImagesR6
