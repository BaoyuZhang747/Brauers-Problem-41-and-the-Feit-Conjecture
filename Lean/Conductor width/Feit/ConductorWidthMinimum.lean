import Feit.ConductorWidthTraceAssembly

/-! The exact lower bound on the number of conductor primes necessary
for width greater than a prescribed integer. -/
noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth

theorem prime_count_of_width_gt {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrreducibleCharacter G) {r : ℕ} (hr : r < width χ.character) :
    2 ^ (r + 1) - 1 ≤ (characterConductor χ.character).primeFactors.card := by
  have hu := width_le_log2 χ
  have hlog : r + 1 ≤ Nat.log2 ((characterConductor χ.character).primeFactors.card + 1) := by
    omega
  have hpow := (Nat.le_log2 (show (characterConductor χ.character).primeFactors.card + 1 ≠ 0
    by omega)).mp hlog
  omega

end Feit.ConductorWidthTrace
