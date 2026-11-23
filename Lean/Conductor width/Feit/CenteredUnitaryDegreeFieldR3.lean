import Feit.CenteredUnitaryHeisenbergR3
import Feit.CenteredUnitaryGradeCardinalityR3
import Feit.PrimeCyclotomicStabilizerR3

/-! Exact degree and value field of the actual centered unitary Heisenberg
character. The next-subgroup quotient, trace-character radical, rational-grade
dimension and parity are all proved dependencies. No index, radical, parity,
Heisenberg character or value-field conclusion is an input to these endpoints.
The support condition is only needed for the nontrivial cyclotomic value field.
This is the local Heisenberg step, not a GGGR or matched-pair conclusion. -/

noncomputable section
namespace Feit.CenteredUnitaryDegreeFieldR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual unitary U1/U2 index counts rational grade-one vectors. -/
theorem normal_index_card :
    (normal F K hquad lengths).index =
      Nat.card (CenteredUnitaryTraceFormR2.rationalGrade F K hquad lengths 1) := by
  rw [CenteredUnitaryGradeCardinalityR3.rationalGrade_card]
  exact CenteredUnitaryFiltrationR2.leading_index_eq_geometric F K hquad lengths 1 (by decide)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The literal source exponent, with parity derived in every characteristic. -/
theorem eta_degree :
    (eta F K hquad lengths p).degree = Nat.card F ^
      (Module.finrank K
        (MatrixWeightTracePairingR2.grade K (CenteredJordanSumR2.weights lengths) 1) / 2) := by
  apply CenteredUnitaryGradeCardinalityR3.eq_degree_of_square_card F K hquad lengths
  exact (eta_degree_sq F K hquad lengths p).trans (normal_index_card F K hquad lengths)

/-- The actual generated intermediate field of the constructed character. -/
theorem eta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (eta F K hquad lengths p).field = cyclotomicField p := by
  rw [eta_field_character, theta_field F K hquad lengths p hsupport]

/-- Characteristic two gives the rational field, without requiring a rational
extension of theta to an isotropic subgroup. -/
theorem eta_field_two (hsupport : ∃ s, 2 ≤ lengths s) (hp : p = 2) :
    (eta F K hquad lengths p).field = ⊥ := by
  rw [eta_field F K hquad lengths p hsupport, hp, FiniteAdditiveCharacterFieldR2.cyclotomic_two]

/-- The full coefficient stabilizer is exactly the stabilizer of the fixed
primitive prime root; this is a pointwise statement about actual character values. -/
theorem eta_coefficient_stabilizer (hsupport : ∃ s, 2 ≤ lengths s) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∀ u, σ (eta F K hquad lengths p u) = eta F K hquad lengths p u) ↔
      σ (FiniteAdditiveCharacterFieldR2.root p) = FiniteAdditiveCharacterFieldR2.root p :=
  PrimeCyclotomicStabilizerR3.fixes_values_iff_root p
    (eta F K hquad lengths p) (eta_field F K hquad lengths p hsupport) σ

end Feit.CenteredUnitaryDegreeFieldR3
