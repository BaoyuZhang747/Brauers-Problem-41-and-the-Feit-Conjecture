import Feit.CenteredUnitaryCayleyR2
import Feit.WeightedUnipotentSubgroupsR2

/-! The actual signed-H unitary subgroup of matrix units, intersected with
the actual positive weight filtration subgroups. The adjoint preserves the
filtration by its proved entry formula and centered weight reversal. -/

noncomputable section
namespace Feit.CenteredUnitaryFiltrationR2
open QuadraticFiniteFieldTraceOneR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open WeightedReversalHermitianR2 WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The genuine unitary subgroup for the constructed signed source form. -/
def unitarySubgroup : Subgroup (SourceMatrix K lengths)ˣ := by
  letI := matrixStarRing F K hquad lengths
  exact (Unitary.toUnits : unitary (SourceMatrix K lengths) →* (SourceMatrix K lengths)ˣ).range

@[simp] theorem mem_unitarySubgroup (u : (SourceMatrix K lengths)ˣ) :
    u ∈ unitarySubgroup F K hquad lengths ↔ IsHUnitary F K hquad lengths u.val := by
  let := matrixStarRing F K hquad lengths
  change (∃ x : unitary (SourceMatrix K lengths), Unitary.toUnits x = u) ↔
    u.val ∈ unitary (SourceMatrix K lengths)
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · intro h
    exact ⟨⟨u.val, h⟩, Units.ext rfl⟩

/-- The actual rational unitary filtration subgroup U_a. -/
def unitaryFiltration (a : ℤ) (ha : 0 < a) : Subgroup (SourceMatrix K lengths)ˣ :=
  unitarySubgroup F K hquad lengths ⊓ unitSubgroup K (CenteredJordanSumR2.weights lengths) a ha

@[simp] theorem mem_unitaryFiltration (a : ℤ) (ha : 0 < a)
    (u : (SourceMatrix K lengths)ˣ) :
    u ∈ unitaryFiltration F K hquad lengths a ha ↔
      IsHUnitary F K hquad lengths u.val ∧
        u.val - 1 ∈ filtration K (CenteredJordanSumR2.weights lengths) a := by
  simp only [unitaryFiltration, Subgroup.mem_inf, mem_unitarySubgroup, mem_unitSubgroup]

theorem unitaryFiltration_antitone (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) :
    unitaryFiltration F K hquad lengths b hb ≤ unitaryFiltration F K hquad lengths a ha := by
  intro u hu
  exact ⟨hu.1, unitSubgroup_antitone K _ a b ha hb hab hu.2⟩

theorem unitaryFiltration_unipotent (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    IsNilpotent (u.val.val - 1) :=
  isNilpotent_of_positive_filtration _ a ha _ u.property.2

/-- Signed transpose and string reversal preserve every actual filtered
piece, including pieces that are not ideals in the full matrix algebra. -/
theorem sourceAdjoint_mem_filtration (a : ℤ) (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a) :
    sourceAdjoint F K hquad lengths x ∈
      filtration K (CenteredJordanSumR2.weights lengths) a := by
  intro i j hij
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths)]
  have hrev : CenteredJordanSumR2.weights lengths (reversal lengths j) -
      CenteredJordanSumR2.weights lengths (reversal lengths i) < a := by
    rw [weights_reversal, weights_reversal]
    omega
  rw [hx _ _ hrev, map_zero, mul_zero, zero_mul]

theorem sourceAdjoint_mem_filtration_iff (a : ℤ) (x : SourceMatrix K lengths) :
    sourceAdjoint F K hquad lengths x ∈ filtration K (CenteredJordanSumR2.weights lengths) a ↔
      x ∈ filtration K (CenteredJordanSumR2.weights lengths) a := by
  constructor
  · intro h
    have hh := sourceAdjoint_mem_filtration F K hquad lengths a _ h
    rwa [sourceAdjoint_involutive] at hh
  · exact sourceAdjoint_mem_filtration F K hquad lengths a x

/-- The actual signed-skew matrices with positive weight support. -/
def skewFiltration (a : ℤ) :=
  {x : SourceMatrix K lengths // x ∈ filtration K (CenteredJordanSumR2.weights lengths) a ∧
    IsHSkew F K hquad lengths x}

end Feit.CenteredUnitaryFiltrationR2
