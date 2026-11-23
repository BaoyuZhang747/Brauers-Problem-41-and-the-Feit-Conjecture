import Feit.MarkedUnitaryParabolicProjectionR6
import Feit.MarkedLinearRadicalPGroupR6

/-! The actual unitary radical is a subgroup of the checked linear radical,
so it is a defining-characteristic p-group without an order premise. -/

noncomputable section
namespace Feit.MarkedUnitaryRadicalPGroupR6
open MarkedLinearParabolicGeometryR6 MarkedUnitaryParabolicProjectionR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v p : ℕ) [CharP F p]

theorem radical_isPGroup : IsPGroup p (unipotentRadical F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hle : unipotentRadical F K hquad l v ≤
      MarkedLinearParabolicProjectionR6.unipotentRadical K l v := by
    rw [unipotentRadical_eq_inter]
    exact inf_le_left
  exact (MarkedLinearRadicalPGroupR6.radical_isPGroup K l v p).of_injective
    (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

theorem radicalInParabolic_isPGroup : IsPGroup p (radicalInParabolic F K hquad l v) :=
  (radical_isPGroup F K hquad l v p).of_equiv
    ((radicalInParabolic F K hquad l v).equivMapOfInjective
      (MarkedUnitaryFlagR6.parabolic F K hquad l v).subtype Subtype.val_injective).symm

end Feit.MarkedUnitaryRadicalPGroupR6
