import Feit.MarkedUnitaryAutomorphismsR6

/-! The marked automorphisms commute with the actual diagonal projection.
These literal squares support inflation and induction covariance. -/

noncomputable section
namespace Feit.MarkedProjectionAutomorphismsR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MatrixGraphFrobeniusR3

section Linear
variable (K : Type*) [Field K] (l v : ℕ)

theorem linear_graph (g : parabolic K l v) :
    (MarkedLinearParabolicProjectionR6.leviProjection K l v
      ⟨MarkedLinearGraphAutomorphismR6.graph K l v g.val,
        (MarkedLinearGraphAutomorphismR6.parabolic_mem_iff K l v g.val).mpr g.property⟩).val =
      MarkedLinearGraphAutomorphismR6.graph K l v
        (MarkedLinearParabolicProjectionR6.leviProjection K l v g).val := by
  apply Units.ext
  ext i j
  change (if block l v i = block l v j then
    g.val.inv ((reversal l v) j) ((reversal l v) i) else 0) =
      (if block l v ((reversal l v) j) = block l v ((reversal l v) i) then
        g.val.inv ((reversal l v) j) ((reversal l v) i) else 0)
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

end Linear

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

theorem unitary_coefficients (τ : K ≃+* K) (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v
      ⟨coefficients τ g.val,
        (MarkedUnitaryAutomorphismsR6.coefficients_parabolic_iff F K hquad l v τ g.val).mpr g.property⟩).val =
      coefficients τ (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v g).val := by
  apply Units.ext
  exact MarkedLinearCoefficientAutomorphismsR6.diagonalPart_map K l v τ g.val.val

theorem unitary_graph (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v
      ⟨MarkedLinearGraphAutomorphismR6.graph K l v g.val,
        (MarkedUnitaryAutomorphismsR6.graph_parabolic_iff F K hquad l v g.val).mpr g.property⟩).val =
      MarkedLinearGraphAutomorphismR6.graph K l v
        (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v g).val := by
  apply Units.ext
  ext i j
  change (if block l v i = block l v j then
    g.val.inv ((reversal l v) j) ((reversal l v) i) else 0) =
      (if block l v ((reversal l v) j) = block l v ((reversal l v) i) then
        g.val.inv ((reversal l v) j) ((reversal l v) i) else 0)
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

end Feit.MarkedProjectionAutomorphismsR6
