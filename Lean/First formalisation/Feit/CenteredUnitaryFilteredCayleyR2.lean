import Feit.CenteredUnitaryFiltrationR2
import Feit.WeightedCayleyFiltrationR2

/-! The literal constructed-delta Cayley equivalence restricts to the
genuine signed unitary subgroup U_a and the actual signed-skew positive
weight filtration. Its leading matrix coordinate is unchanged. -/

noncomputable section
namespace Feit.CenteredUnitaryFiltrationR2
open QuadraticFiniteFieldTraceOneR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open WeightedMatrixFiltrationR2 AllCharacteristicCayleyR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem sourceCayley_mem_filtration (a : ℤ) (ha : 0 < a)
    (u : SourceMatrix K lengths)
    (hu : u - 1 ∈ filtration K (CenteredJordanSumR2.weights lengths) a) :
    sourceCayley F K hquad lengths u ∈ filtration K (CenteredJordanSumR2.weights lengths) a :=
  cayley_mem_filtration _ _ (delta_add_sigma F K hquad) _ a ha u hu

theorem sourceUncayley_sub_one_mem_filtration (a : ℤ) (ha : 0 < a)
    (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a) :
    sourceUncayley F K hquad lengths x - 1 ∈ filtration K (CenteredJordanSumR2.weights lengths) a :=
  uncayley_sub_one_mem_filtration _ _ (delta_add_sigma F K hquad) _ a ha x hx

theorem uncayleyUnit_mem_unitaryFiltration (a : ℤ) (ha : 0 < a)
    (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a)
    (hskew : IsHSkew F K hquad lengths x) :
    uncayleyUnit (delta F K hquad) (sigma F K hquad (delta F K hquad)) x
      (isNilpotent_of_positive_filtration _ a ha x hx) ∈
        unitaryFiltration F K hquad lengths a ha := by
  rw [mem_unitaryFiltration, uncayleyUnit_val]
  exact ⟨sourceUncayley_unitary F K hquad lengths x
    (isNilpotent_of_positive_filtration _ a ha x hx) hskew,
    sourceUncayley_sub_one_mem_filtration F K hquad lengths a ha x hx⟩

/-- A canonical actual unit of U_a, from the source inverse Cayley formula. -/
def uncayleyUnitInFiltration (a : ℤ) (ha : 0 < a)
    (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a)
    (hskew : IsHSkew F K hquad lengths x) : unitaryFiltration F K hquad lengths a ha :=
  ⟨uncayleyUnit (delta F K hquad) (sigma F K hquad (delta F K hquad)) x
      (isNilpotent_of_positive_filtration _ a ha x hx),
    uncayleyUnit_mem_unitaryFiltration F K hquad lengths a ha x hx hskew⟩

@[simp] theorem uncayleyUnitInFiltration_val (a : ℤ) (ha : 0 < a)
    (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a)
    (hskew : IsHSkew F K hquad lengths x) :
    (uncayleyUnitInFiltration F K hquad lengths a ha x hx hskew).val.val =
      sourceUncayley F K hquad lengths x :=
  uncayleyUnit_val _ _ x (isNilpotent_of_positive_filtration _ a ha x hx)

/-- Forward Cayley on an actual element of U_a gives a skew filtered matrix. -/
def cayleyInSkewFiltration (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) : skewFiltration F K hquad lengths a :=
  ⟨sourceCayley F K hquad lengths u.val.val,
    sourceCayley_mem_filtration F K hquad lengths a ha u.val.val u.property.2,
    sourceCayley_skew F K hquad lengths u.val.val
      (unitaryFiltration_unipotent F K hquad lengths a ha u)
      ((mem_unitaryFiltration F K hquad lengths a ha u.val).mp u.property).1⟩

@[simp] theorem cayleyInSkewFiltration_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (cayleyInSkewFiltration F K hquad lengths a ha u).val =
      sourceCayley F K hquad lengths u.val.val := rfl

/-- The actual filtered unitary Cayley equivalence, in every characteristic. -/
def skewFiltrationEquivUnitaryFiltration (a : ℤ) (ha : 0 < a) :
    skewFiltration F K hquad lengths a ≃ unitaryFiltration F K hquad lengths a ha where
  toFun x := uncayleyUnitInFiltration F K hquad lengths a ha x.val x.property.1 x.property.2
  invFun := cayleyInSkewFiltration F K hquad lengths a ha
  left_inv x := by
    apply Subtype.ext
    rw [cayleyInSkewFiltration_val, uncayleyUnitInFiltration_val]
    exact cayley_uncayley _ _ (delta_add_sigma F K hquad) x.val
      (isNilpotent_of_positive_filtration _ a ha x.val x.property.1)
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    rw [uncayleyUnitInFiltration_val, cayleyInSkewFiltration_val]
    exact uncayley_cayley _ _ (delta_add_sigma F K hquad) u.val.val
      (unitaryFiltration_unipotent F K hquad lengths a ha u)

theorem sourceCayley_error_mem_filtration (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    sourceCayley F K hquad lengths u.val.val - (u.val.val - 1) ∈
      filtration K (CenteredJordanSumR2.weights lengths) (2 * a) :=
  cayley_sub_mem_filtration _ _ (delta_add_sigma F K hquad) _ a ha _ u.property.2

theorem sourceUncayley_error_mem_filtration (a : ℤ) (ha : 0 < a)
    (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a) :
    sourceUncayley F K hquad lengths x - 1 - x ∈
      filtration K (CenteredJordanSumR2.weights lengths) (2 * a) :=
  uncayley_sub_one_sub_mem_filtration _ _ (delta_add_sigma F K hquad) _ a ha x hx

/-- The actual degree-a component of the resulting group element is X_a. -/
theorem uncayleyUnitInFiltration_component (a : ℤ) (ha : 0 < a)
    (x : SourceMatrix K lengths)
    (hx : x ∈ filtration K (CenteredJordanSumR2.weights lengths) a)
    (hskew : IsHSkew F K hquad lengths x) :
    component K (CenteredJordanSumR2.weights lengths) a
        ((uncayleyUnitInFiltration F K hquad lengths a ha x hx hskew).val.val - 1) =
      component K (CenteredJordanSumR2.weights lengths) a x := by
  rw [uncayleyUnitInFiltration_val]
  exact component_uncayley_sub_one _ _ (delta_add_sigma F K hquad) _ a ha x hx

end Feit.CenteredUnitaryFiltrationR2
