import Feit.CenteredUnipotentHeisenbergR2
import Feit.CenteredDegreeRecoveryR2

/-! Exact degree and literal uniform-string specialization of the constructed
linear Heisenberg character. This is the U1/U2 character paragraph of the
source, not the later selection, ambient-group or matched-pair conclusion. -/

noncomputable section
namespace Feit.CenteredUnipotentCharacterValuesR2
open CenteredUnipotentHeisenbergR2 CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (K : Type*) [Field K] [Finite K] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem eta_degree : (eta K lengths p).degree =
    Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) :=
  CenteredDegreeRecoveryR2.centered_degree_of_square_index K lengths _ (eta_degree_sq K lengths p)

theorem eta_field_of_two (h : ∃ s, 2 ≤ lengths s) (hp : p = 2) :
    (eta K lengths p).field = ⊥ := by
  rw [eta_field K lengths p h, hp, FiniteAdditiveCharacterFieldR2.cyclotomic_two]

theorem exists_unique_with_source_values (h : ∃ s, 2 ≤ lengths s) :
    ∃! χ : Irr (upper K lengths),
      Irr.LiesAbove (normal K lengths).subtype
        (FiniteHeisenbergCharacterR2.line (normal K lengths) (theta K lengths p)) χ ∧
      (∀ v : normal K lengths, χ (v : upper K lengths) = (χ.degree : ℂ) * (theta K lengths p v : ℂ)) ∧
      (∀ u : upper K lengths, u ∉ normal K lengths → χ u = 0) ∧
      χ.degree = Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) ∧
      χ.field = cyclotomicField p := by
  refine ⟨eta K lengths p, ⟨eta_liesAbove K lengths p, eta_on_normal K lengths p,
    eta_off_normal K lengths p, eta_degree K lengths p, eta_field K lengths p h⟩, ?_⟩
  intro χ hχ
  exact (FiniteHeisenbergCharacterR2.liesAbove_iff_eq _ _
    (theta_invariant K lengths p) (commutator_mem_normal K lengths)
    (theta_radical K lengths p) χ).mp hχ.1

/-- The actual source order of the distinct string lengths ka,...,k. -/
def uniformLengths (k a : ℕ) (i : Fin a) : ℕ := k * (a - i.val)

theorem uniform_nontrivial (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    ∃ i, 2 ≤ uniformLengths k a i := by
  refine ⟨⟨0, ha⟩, ?_⟩
  change 2 ≤ k * (a - 0)
  simp only [Nat.sub_zero]
  calc
    2 ≤ k := hk
    _ = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * a := Nat.mul_le_mul_left k ha

theorem uniform_linear_heisenberg (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    orderOf (theta K (uniformLengths k a) p) = p ∧
      (eta K (uniformLengths k a) p).degree = Nat.card K ^
        (Module.finrank K (grade K (weights (uniformLengths k a)) 1) / 2) ∧
      (eta K (uniformLengths k a) p).field = cyclotomicField p ∧
      (∀ v : normal K (uniformLengths k a),
        eta K (uniformLengths k a) p (v : upper K (uniformLengths k a)) =
          ((eta K (uniformLengths k a) p).degree : ℂ) * (theta K (uniformLengths k a) p v : ℂ)) ∧
      (∀ u : upper K (uniformLengths k a), u ∉ normal K (uniformLengths k a) →
        eta K (uniformLengths k a) p u = 0) :=
  ⟨theta_order K _ p (uniform_nontrivial k a hk ha), eta_degree K _ p,
    eta_field K _ p (uniform_nontrivial k a hk ha), eta_on_normal K _ p, eta_off_normal K _ p⟩

end Feit.CenteredUnipotentCharacterValuesR2
