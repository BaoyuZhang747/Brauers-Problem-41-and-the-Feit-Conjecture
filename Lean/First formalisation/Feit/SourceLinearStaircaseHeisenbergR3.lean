import Feit.CenteredUnipotentCharacterValuesR2

/-! The unipotent linear source uses the literal strings a,a-1,...,1.
The uniform linear counterpart and the generic uniqueness/value theorem are
already proved in CenteredUnipotentCharacterValuesR2 and are reused here. -/

noncomputable section
namespace Feit.SourceLinearStaircaseHeisenbergR3
open CenteredUnipotentHeisenbergR2 CenteredUnipotentCharacterValuesR2
open MatrixWeightTracePairingR2 CenteredJordanSumR2

variable (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem unipotent_support (a : ℕ) (ha : 2 ≤ a) : ∃ i, 2 ≤ uniformLengths 1 a i := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  simpa [uniformLengths] using ha

theorem unipotent_heisenberg (a : ℕ) (ha : 2 ≤ a) :
    orderOf (theta K (uniformLengths 1 a) p) = p ∧
      (eta K (uniformLengths 1 a) p).degree =
        Nat.card K ^ (Module.finrank K (grade K (weights (uniformLengths 1 a)) 1) / 2) ∧
      (eta K (uniformLengths 1 a) p).field = cyclotomicField p ∧
      (∀ v : normal K (uniformLengths 1 a),
        eta K (uniformLengths 1 a) p (v : upper K (uniformLengths 1 a)) =
          ((eta K (uniformLengths 1 a) p).degree : ℂ) * (theta K (uniformLengths 1 a) p v : ℂ)) ∧
      (∀ u : upper K (uniformLengths 1 a), u ∉ normal K (uniformLengths 1 a) →
        eta K (uniformLengths 1 a) p u = 0) :=
  ⟨theta_order K _ p (unipotent_support a ha), eta_degree K _ p,
    eta_field K _ p (unipotent_support a ha), eta_on_normal K _ p, eta_off_normal K _ p⟩

theorem unipotent_field_two (a : ℕ) (ha : 2 ≤ a) (hp : p = 2) :
    (eta K (uniformLengths 1 a) p).field = ⊥ :=
  eta_field_of_two K _ p (unipotent_support a ha) hp

end Feit.SourceLinearStaircaseHeisenbergR3
