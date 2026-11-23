import Feit.UnitaryCommonSchurLabelsR6

/-! Literal rank transport of the common-alphabet label equivalence.
The original same-psi dual label is unchanged under the proved rank identity. -/
noncomputable section
namespace Feit.UnitaryCommonLabelRankCastR6
open UnitaryCommonSchurLabelsR6 FiniteTorusDualLabelsR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) (hab : a = b)

theorem labelEquiv_cast (i : Index F L N a) :
    labelEquiv F L p psi N b hb
      (cast (congrArg (fun r => Index F L N r) hab) i) =
    cast (congrArg (UnitaryLabels F L) hab)
      (labelEquiv F L p psi N a ha i) := by
  cases hab
  rfl

end Feit.UnitaryCommonLabelRankCastR6
