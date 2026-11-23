import Feit.CenteredUnitaryDegreeFieldR3
import Feit.UnitaryStaircaseParametersR3

/-! The local unitary Heisenberg paragraphs of the uniform and unipotent
staircase constructions. The groups, trace character and unique irreducible
are the actual constructed matrix objects. Literal descending source lengths
discharge support; all fields and exact degrees are derived. Ambient GGGR
identification, selection and the final matched-pair propositions are not
asserted by this local source specialization. -/

noncomputable section
namespace Feit.SourceUnitaryStaircaseHeisenbergR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
open CenteredUnitaryDegreeFieldR3 UniformStaircaseLengthsR2
open MatrixWeightTracePairingR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem exists_unique_source_values (hsupport : ∃ s, 2 ≤ lengths s) :
    ∃! χ : Irr (upper F K hquad lengths),
      Irr.LiesAbove (normal F K hquad lengths).subtype
        (FiniteHeisenbergCharacterR2.line (normal F K hquad lengths) (theta F K hquad lengths p)) χ ∧
      (∀ v : normal F K hquad lengths,
        χ (v : upper F K hquad lengths) = (χ.degree : ℂ) * (theta F K hquad lengths p v : ℂ)) ∧
      (∀ u : upper F K hquad lengths, u ∉ normal F K hquad lengths → χ u = 0) ∧
      χ.degree = Nat.card F ^
        (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1) / 2) ∧
      χ.field = cyclotomicField p := by
  refine ⟨eta F K hquad lengths p,
    ⟨eta_liesAbove F K hquad lengths p, eta_on_normal F K hquad lengths p,
      eta_off_normal F K hquad lengths p, eta_degree F K hquad lengths p,
      eta_field F K hquad lengths p hsupport⟩, ?_⟩
  intro χ hχ
  exact (liesAbove_iff_eq F K hquad lengths p χ).mp hχ.1

/-- Uniform source lengths ka,k(a-1),...,k, including a=1. -/
theorem uniform_heisenberg (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    orderOf (theta F K hquad (UniformStaircaseLengthsR2.lengths k a) p) = p ∧
      (eta F K hquad (UniformStaircaseLengthsR2.lengths k a) p).degree =
        Nat.card F ^ (Module.finrank K
          (grade K (CenteredJordanSumR2.weights (UniformStaircaseLengthsR2.lengths k a)) 1) / 2) ∧
      (eta F K hquad (UniformStaircaseLengthsR2.lengths k a) p).field = cyclotomicField p ∧
      (∀ v : normal F K hquad (UniformStaircaseLengthsR2.lengths k a),
        eta F K hquad (UniformStaircaseLengthsR2.lengths k a) p v =
          ((eta F K hquad (UniformStaircaseLengthsR2.lengths k a) p).degree : ℂ) *
            (theta F K hquad (UniformStaircaseLengthsR2.lengths k a) p v : ℂ)) ∧
      (∀ u : upper F K hquad (UniformStaircaseLengthsR2.lengths k a),
        u ∉ normal F K hquad (UniformStaircaseLengthsR2.lengths k a) →
          eta F K hquad (UniformStaircaseLengthsR2.lengths k a) p u = 0) :=
  ⟨theta_order F K hquad _ p (contains_nontrivial_string k a hk ha),
    eta_degree F K hquad _ p, eta_field F K hquad _ p (contains_nontrivial_string k a hk ha),
    eta_on_normal F K hquad _ p, eta_off_normal F K hquad _ p⟩

/-- The unipotent source uses a,a-1,...,1. Only its local a>=2 hypothesis
is needed here; no global irreducible or GGGR multiplicity is assumed. -/
theorem unipotent_heisenberg (a : ℕ) (ha : 2 ≤ a) :
    orderOf (theta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p) = p ∧
      (eta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p).degree =
        Nat.card F ^ (Module.finrank K
          (grade K (CenteredJordanSumR2.weights (UniformStaircaseLengthsR2.lengths 1 a)) 1) / 2) ∧
      (eta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p).field = cyclotomicField p ∧
      (∀ v : normal F K hquad (UniformStaircaseLengthsR2.lengths 1 a),
        eta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p v =
          ((eta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p).degree : ℂ) *
            (theta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p v : ℂ)) ∧
      (∀ u : upper F K hquad (UniformStaircaseLengthsR2.lengths 1 a),
        u ∉ normal F K hquad (UniformStaircaseLengthsR2.lengths 1 a) →
          eta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p u = 0) :=
  ⟨theta_order F K hquad _ p (UnitaryStaircaseParametersR3.unipotent_contains_nontrivial a ha),
    eta_degree F K hquad _ p,
    eta_field F K hquad _ p (UnitaryStaircaseParametersR3.unipotent_contains_nontrivial a ha),
    eta_on_normal F K hquad _ p, eta_off_normal F K hquad _ p⟩

theorem unipotent_field_two (a : ℕ) (ha : 2 ≤ a) (hp : p = 2) :
    (eta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p).field = ⊥ := by
  rw [eta_field F K hquad _ p (UnitaryStaircaseParametersR3.unipotent_contains_nontrivial a ha),
    hp, FiniteAdditiveCharacterFieldR2.cyclotomic_two]

end Feit.SourceUnitaryStaircaseHeisenbergR3
