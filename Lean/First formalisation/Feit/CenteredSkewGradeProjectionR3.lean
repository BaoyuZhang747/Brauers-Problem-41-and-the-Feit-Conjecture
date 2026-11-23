import Feit.CenteredUnitaryTraceFormR2
import Feit.CenteredUnitaryFiltrationR2
import Feit.WeightedMatrixComponentsR2

/-! Literal weight projection for the actual signed Hermitian rational form.
The adjoint commutes with each entry projection. Consequently the rational
skew filtration splits into its rational homogeneous grade and its next
filtration piece. No dimension, surjectivity or kernel assertion is assumed. -/

noncomputable section
namespace Feit.CenteredSkewGradeProjectionR3
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2
open CenteredStringHermitianR2 CenteredUnitaryCayleyR2 CenteredUnitaryTraceFormR2
open WeightedMatrixFiltrationR2 WeightedReversalHermitianR2 WeightedHermitianGradeR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual entry projection commutes with the signed, scaled adjoint. -/
theorem component_adjoint (a : ℤ) (x : SourceMatrix K lengths) :
    component K (CenteredJordanSumR2.weights lengths) a
        (sourceAdjoint F K hquad lengths x) =
      sourceGradeAdjoint F K hquad lengths a
        (component K (CenteredJordanSumR2.weights lengths) a x) := by
  apply Subtype.ext
  ext i j
  change (if CenteredJordanSumR2.weights lengths i -
      CenteredJordanSumR2.weights lengths j = a then
      sourceAdjoint F K hquad lengths x i j else 0) = _
  change _ = adjoint (sigma F K hquad) (reversal lengths)
    (coefficients F K hquad lengths)
    (component K (CenteredJordanSumR2.weights lengths) a x).val i j
  rw [adjoint_apply _ _ _ (reversal_involutive lengths), component_apply]
  have he : CenteredJordanSumR2.weights lengths (reversal lengths j) -
      CenteredJordanSumR2.weights lengths (reversal lengths i) =
      CenteredJordanSumR2.weights lengths i - CenteredJordanSumR2.weights lengths j := by
    rw [weights_reversal, weights_reversal]
    omega
  rw [he]
  split_ifs with hij
  · exact adjoint_apply _ _ _ (reversal_involutive lengths) x i j
  · rw [map_zero, mul_zero, zero_mul]

/-- Every homogeneous component of an actual skew matrix is in the exact
rational grade used by the trace-duality construction. -/
theorem component_mem_rationalGrade (a : ℤ) (x : SourceMatrix K lengths)
    (hskew : IsHSkew F K hquad lengths x) :
    component K (CenteredJordanSumR2.weights lengths) a x ∈
      rationalGrade F K hquad lengths a := by
  change sourceGradeAdjoint F K hquad lengths a
    (component K (CenteredJordanSumR2.weights lengths) a x) =
      -component K (CenteredJordanSumR2.weights lengths) a x
  rw [← component_adjoint, hskew, map_neg]

/-- The actual rational skew matrices in the given weight filtration. -/
def rationalFiltration (a : ℤ) : Submodule F (SourceMatrix K lengths) :=
  (filtration K (CenteredJordanSumR2.weights lengths) a).restrictScalars F ⊓
    skewSpace F (adjointLinear (sigma F K hquad) (reversal lengths)
      (coefficients F K hquad lengths) (reversal_involutive lengths))

@[simp] theorem mem_rationalFiltration (a : ℤ) (x : SourceMatrix K lengths) :
    x ∈ rationalFiltration F K hquad lengths a ↔
      x ∈ filtration K (CenteredJordanSumR2.weights lengths) a ∧
        IsHSkew F K hquad lengths x := Iff.rfl

/-- The literal leading projection, linear over the actual fixed field. -/
def leadingProjection (a : ℤ) : rationalFiltration F K hquad lengths a →ₗ[F]
    rationalGrade F K hquad lengths a where
  toFun x := ⟨component K (CenteredJordanSumR2.weights lengths) a x.val,
    component_mem_rationalGrade F K hquad lengths a x.val x.property.2⟩
  map_add' x y := Subtype.ext ((component K _ a).map_add x.val y.val)
  map_smul' c x := Subtype.ext (((component K _ a).restrictScalars F).map_smul c x.val)

@[simp] theorem leadingProjection_val (a : ℤ) (x : rationalFiltration F K hquad lengths a) :
    (leadingProjection F K hquad lengths a x).val =
      component K (CenteredJordanSumR2.weights lengths) a x.val := rfl

/-- Inclusion of the actual rational homogeneous grade supplies a section. -/
def gradeSection (a : ℤ) : rationalGrade F K hquad lengths a →ₗ[F]
    rationalFiltration F K hquad lengths a where
  toFun x := ⟨x.val.val, grade_le_filtration _ a a le_rfl x.val.property,
    congrArg Subtype.val x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem gradeSection_val (a : ℤ) (x : rationalGrade F K hquad lengths a) :
    (gradeSection F K hquad lengths a x).val = x.val.val := rfl

@[simp] theorem leadingProjection_section (a : ℤ) (x : rationalGrade F K hquad lengths a) :
    leadingProjection F K hquad lengths a (gradeSection F K hquad lengths a x) = x := by
  apply Subtype.ext
  exact component_grade K _ a x.val

theorem leadingProjection_surjective (a : ℤ) :
    Function.Surjective (leadingProjection F K hquad lengths a) := by
  intro x
  exact ⟨gradeSection F K hquad lengths a x, leadingProjection_section F K hquad lengths a x⟩

theorem rationalFiltration_antitone {a b : ℤ} (hab : a ≤ b) :
    rationalFiltration F K hquad lengths b ≤ rationalFiltration F K hquad lengths a :=
  fun _ hx => ⟨filtration_antitone _ hab hx.1, hx.2⟩

/-- Exact kernel on the actual matrix carrier, not a dimension comparison. -/
theorem leadingProjection_eq_zero_iff (a : ℤ) (x : rationalFiltration F K hquad lengths a) :
    leadingProjection F K hquad lengths a x = 0 ↔
      x.val ∈ rationalFiltration F K hquad lengths (a + 1) := by
  constructor
  · intro h
    exact ⟨(component_eq_zero_iff_mem_next K _ a x.val x.property.1).mp
      (congrArg Subtype.val h), x.property.2⟩
  · intro h
    apply Subtype.ext
    exact component_zero_of_mem_next K _ a x.val h.1

theorem leadingProjection_ker (a : ℤ) :
    (leadingProjection F K hquad lengths a).ker =
      (rationalFiltration F K hquad lengths (a + 1)).comap
        (rationalFiltration F K hquad lengths a).subtype := by
  ext x
  exact leadingProjection_eq_zero_iff F K hquad lengths a x

/-- The actual next filtered skew remainder X minus its homogeneous part. -/
def remainder (a : ℤ) : rationalFiltration F K hquad lengths a →ₗ[F]
    rationalFiltration F K hquad lengths (a + 1) where
  toFun x := ⟨x.val - (leadingProjection F K hquad lengths a x).val.val,
    sub_component_mem_next K _ a x.val x.property.1,
    ((rationalFiltration F K hquad lengths a).sub_mem x.property
      (gradeSection F K hquad lengths a
        (leadingProjection F K hquad lengths a x)).property).2⟩
  map_add' x y := by
    apply Subtype.ext
    change x.val + y.val - ((component K _ a) (x.val + y.val)).val =
      (x.val - ((component K _ a) x.val).val) + (y.val - ((component K _ a) y.val).val)
    rw [map_add]
    change x.val + y.val - (((component K _ a) x.val).val + ((component K _ a) y.val).val) = _
    abel
  map_smul' c x := by
    apply Subtype.ext
    change c • x.val - (((component K _ a).restrictScalars F) (c • x.val)).val =
      c • (x.val - ((component K _ a) x.val).val)
    rw [map_smul]
    exact (smul_sub c _ _).symm

/-- Concrete direct-sum coordinates, with inverse the actual sum of matrices. -/
def splitEquiv (a : ℤ) : rationalFiltration F K hquad lengths a ≃ₗ[F]
    rationalGrade F K hquad lengths a × rationalFiltration F K hquad lengths (a + 1) where
  toFun x := ⟨leadingProjection F K hquad lengths a x, remainder F K hquad lengths a x⟩
  invFun p := ⟨p.1.val.val + p.2.val,
    (rationalFiltration F K hquad lengths a).add_mem
      (gradeSection F K hquad lengths a p.1).property
      (rationalFiltration_antitone F K hquad lengths (by omega : a ≤ a + 1) p.2.property)⟩
  left_inv x := by
    apply Subtype.ext
    change (leadingProjection F K hquad lengths a x).val.val +
      (x.val - (leadingProjection F K hquad lengths a x).val.val) = x.val
    abel
  right_inv p := by
    have hc : component K (CenteredJordanSumR2.weights lengths) a (p.1.val.val + p.2.val) =
        p.1.val := by
      rw [map_add, component_grade, component_zero_of_mem_next K _ a p.2.val p.2.property.1,
        add_zero]
    apply Prod.ext
    · apply Subtype.ext
      exact hc
    · apply Subtype.ext
      change p.1.val.val + p.2.val -
        (component K (CenteredJordanSumR2.weights lengths) a (p.1.val.val + p.2.val)).val = p.2.val
      rw [hc]
      abel
  map_add' x y := Prod.ext ((leadingProjection F K hquad lengths a).map_add x y)
    ((remainder F K hquad lengths a).map_add x y)
  map_smul' c x := Prod.ext ((leadingProjection F K hquad lengths a).map_smul c x)
    ((remainder F K hquad lengths a).map_smul c x)

end Feit.CenteredSkewGradeProjectionR3
