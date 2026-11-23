import Feit.ModularCoefficientHom
import Feit.NormalRepresentationInertia
import Mathlib.Data.Nat.Factorization.Basic

/-! The exact elementary consequences of the published defect-zero input.
When the SAME actual normal reduction is simple, its multiplicity in itself
is one and its ambient conjugate equivalences are supplied by the SAME
ambient module. No invariant constituent or multiplicity-one outcome is
postulated. Navarro's defect-zero irreducibility itself remains precise input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalDefectZeroReductionR51

variable {K G V : Type} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (N : Subgroup G) [N.Normal] (tau : Representation K G V)

/-- The actual ambient matrix intertwines its normal restriction with its
literal conjugate. This uses no arbitrary normal-module invariance input. -/
def original_normal_conjugate (g : G) :
    Representation.Equiv (tau.comp N.subtype)
      (NormalRepresentationInertia.conjugate N (tau.comp N.subtype) g) where
  __ := LinearMap.GeneralLinearGroup.toLinearEquiv (tau.asGroupHom g)
  isIntertwining' n := by
    change tau g * tau (n : G) = tau (g * (n : G) * g⁻¹) * tau g
    rw [← map_mul, ← map_mul]
    simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- A simple actual normal reduction occurs with coefficient exactly one. -/
theorem original_simple_coefficient
    [Representation.IsIrreducible (tau.comp N.subtype)] :
    ModularCoefficientHom.coefficient N (tau.comp N.subtype) tau = 1 := by
  exact CompositionMultiplicity.multiplicity_self _

/-- The original codegree identity and nondivisibility give exactly the
valuation equality used by Navarro's defect-zero theorem. -/
theorem original_defect_zero_factorization (size degree C ell : ℕ)
    (hdegree : degree ≠ 0) (hC : C ≠ 0) (hsize : size = degree * C)
    (hellC : ¬ell ∣ C) : size.factorization ell = degree.factorization ell := by
  rw [hsize, Nat.factorization_mul hdegree hC, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hellC, add_zero]

end Feit.E8CubicOriginalDefectZeroReductionR51
