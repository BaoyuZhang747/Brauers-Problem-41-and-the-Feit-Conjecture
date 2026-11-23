import Feit.CenteredUnitaryFiltrationR2
import Feit.DescendedTraceCharacterTransportR2

/-! Actual coefficient transport to the transformed signed Hermitian form.
The target groups are concrete coefficient images, and their membership is
proved equivalent to the literal transformed Gram equation and unchanged
weight support. The chosen Hermitian form is never assumed fixed. -/

noncomputable section
namespace Feit.CenteredUnitaryCoefficientGroupsR3
open CenteredStringHermitianR2 CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open QuadraticFiniteFieldTraceOneR2 WeightedMatrixFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

def matrixEquiv : SourceMatrix K lengths ≃+* SourceMatrix K lengths := τ.mapMatrix
def unitsEquiv : (SourceMatrix K lengths)ˣ ≃* (SourceMatrix K lengths)ˣ :=
  Units.mapEquiv (matrixEquiv K lengths τ).toMulEquiv

@[simp] theorem unitsEquiv_val (u : (SourceMatrix K lengths)ˣ) :
    (unitsEquiv K lengths τ u).val = u.val.map τ := rfl

@[simp] theorem unitsEquiv_symm_val (u : (SourceMatrix K lengths)ˣ) :
    ((unitsEquiv K lengths τ).symm u).val = u.val.map τ.symm := rfl

/-- Coefficient automorphisms commute with the actual q-power involution. -/
theorem sigma_commute (x : K) :
    sigma F K hquad (τ x) = τ (sigma F K hquad x) := by
  simp only [sigma_apply, map_pow]

omit [Fintype S] [DecidableEq S] in
theorem map_sigma_transpose (X : SourceMatrix K lengths) :
    ((X.map (sigma F K hquad)).transpose).map τ =
      ((X.map τ).map (sigma F K hquad)).transpose := by
  ext i j
  exact (sigma_commute F K hquad τ (X j i)).symm

def transformedForm : SourceMatrix K lengths := (hermitianForm F K hquad lengths).map τ

theorem transformedForm_hermitian :
    ((transformedForm F K hquad lengths τ).map (sigma F K hquad)).transpose =
      transformedForm F K hquad lengths τ := by
  rw [transformedForm, ← map_sigma_transpose, hermitianForm_hermitian]

theorem transformedForm_isUnit : IsUnit (transformedForm F K hquad lengths τ) := by
  have h : IsUnit (hermitianForm F K hquad lengths) :=
    ⟨⟨hermitianForm F K hquad lengths, (hermitianForm F K hquad lengths)⁻¹,
      hermitianForm_mul_inverse F K hquad lengths,
      hermitianForm_inverse_mul F K hquad lengths⟩, rfl⟩
  exact h.map (matrixEquiv K lengths τ).toMonoidHom

theorem gram_map (X : SourceMatrix K lengths) :
    (((X.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths * X).map τ) =
      ((X.map τ).map (sigma F K hquad)).transpose * transformedForm F K hquad lengths τ *
        X.map τ := by
  rw [Matrix.map_mul, Matrix.map_mul, map_sigma_transpose]
  rfl

theorem coefficient_unitary_iff_gram (u : (SourceMatrix K lengths)ˣ) :
    IsHUnitary F K hquad lengths u.val ↔
      (((unitsEquiv K lengths τ u).val).map (sigma F K hquad)).transpose *
        transformedForm F K hquad lengths τ * (unitsEquiv K lengths τ u).val =
          transformedForm F K hquad lengths τ := by
  rw [isHUnitary_iff_gram F K hquad lengths u.val u.isUnit]
  constructor
  · intro h
    have he := congrArg (fun X : SourceMatrix K lengths => X.map τ) h
    rwa [gram_map] at he
  · intro h
    apply (matrixEquiv K lengths τ).injective
    change (((u.val.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths *
      u.val).map τ) = (hermitianForm F K hquad lengths).map τ
    rwa [gram_map]

@[simp] theorem map_sub_one (X : SourceMatrix K lengths) :
    (X - 1).map τ = X.map τ - 1 := by
  change matrixEquiv K lengths τ (X - 1) = matrixEquiv K lengths τ X - 1
  rw [map_sub, map_one]

theorem map_mem_filtration_iff (a : ℤ) (X : SourceMatrix K lengths) :
    X.map τ ∈ filtration K (CenteredJordanSumR2.weights lengths) a ↔
      X ∈ filtration K (CenteredJordanSumR2.weights lengths) a := by
  constructor
  · intro h i j hij
    apply τ.injective
    have he := h i j hij
    change τ (X i j) = 0 at he
    exact he.trans (map_zero τ).symm
  · intro h i j hij
    change τ (X i j) = 0
    rw [h i j hij, map_zero]

/-- The actual target group, with its matrix membership characterized below. -/
def transformedFiltration (a : ℤ) (ha : 0 < a) : Subgroup (SourceMatrix K lengths)ˣ :=
  (unitaryFiltration F K hquad lengths a ha).map (unitsEquiv K lengths τ).toMonoidHom

/-- A genuine coefficient group isomorphism, with its literal matrix value. -/
def filtrationEquiv (a : ℤ) (ha : 0 < a) :
    unitaryFiltration F K hquad lengths a ha ≃*
      transformedFiltration F K hquad lengths τ a ha :=
  (unitsEquiv K lengths τ).subgroupMap (unitaryFiltration F K hquad lengths a ha)

@[simp] theorem filtrationEquiv_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (filtrationEquiv F K hquad lengths τ a ha u).val.val = u.val.val.map τ := rfl

/-- The target is exactly the unitary group for the transformed Gram form,
intersected with the same literal weight filtration. -/
theorem mem_transformedFiltration (a : ℤ) (ha : 0 < a) (u : (SourceMatrix K lengths)ˣ) :
    u ∈ transformedFiltration F K hquad lengths τ a ha ↔
      (u.val.map (sigma F K hquad)).transpose * transformedForm F K hquad lengths τ * u.val =
          transformedForm F K hquad lengths τ ∧
        u.val - 1 ∈ filtration K (CenteredJordanSumR2.weights lengths) a := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' := (mem_unitaryFiltration F K hquad lengths a ha v).mp hv
    refine ⟨(coefficient_unitary_iff_gram F K hquad lengths τ v).mp hv'.1, ?_⟩
    change v.val.map τ - 1 ∈ _
    have h := (map_mem_filtration_iff K lengths τ a (v.val - 1)).mpr hv'.2
    simpa only [map_sub_one] using h
  · intro h
    let v := (unitsEquiv K lengths τ).symm u
    have he : unitsEquiv K lengths τ v = u := (unitsEquiv K lengths τ).apply_symm_apply u
    refine ⟨v, ?_, he⟩
    apply (mem_unitaryFiltration F K hquad lengths a ha v).mpr
    refine ⟨(coefficient_unitary_iff_gram F K hquad lengths τ v).mpr ?_, ?_⟩
    · simpa only [he] using h.1
    · apply (map_mem_filtration_iff K lengths τ a (v.val - 1)).mp
      have hev : v.val.map τ = u.val := congrArg Units.val he
      simpa only [map_sub_one, hev] using h.2

theorem transformedFiltration_antitone (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) :
    transformedFiltration F K hquad lengths τ b hb ≤
      transformedFiltration F K hquad lengths τ a ha :=
  Subgroup.map_mono (unitaryFiltration_antitone F K hquad lengths a b ha hb hab)

end Feit.CenteredUnitaryCoefficientGroupsR3
