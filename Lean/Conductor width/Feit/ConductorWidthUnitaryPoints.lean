import Feit.ConductorWidthUnitaryTransitive

/-! The actual action on isotropic projective points. Points are normalized
as infinity or an affine Hermitian chart point; normalization is proved to
identify exactly nonzero scalar multiples of the original vectors. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

abbrev ProjectivePoint := Option (AffineChart q)

def scaleVector (s : (QuadraticField q)ˣ) (v : IsotropicVector q) : IsotropicVector q :=
  ⟨fun i => s.val * v.val i, by
    constructor
    · intro h
      apply v.property.1
      funext i
      exact (mul_eq_zero.mp (congrFun h i)).resolve_left s.ne_zero
    · simp only [hermitianValue, map_mul]
      have hv := v.property.2
      unfold hermitianValue at hv
      linear_combination (frob q s.val * s.val) * hv⟩

theorem scaleVector_infinity (s t : (QuadraticField q)ˣ) :
    scaleVector q s (infinityVector q t) = infinityVector q (s * t) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [scaleVector, infinityVector]

theorem scaleVector_chart (s t : (QuadraticField q)ˣ) (p : AffineChart q) :
    scaleVector q s (chartVector q t p) = chartVector q (s * t) p := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [scaleVector, chartVector, mul_assoc]

def pointRepresentative : ProjectivePoint q → IsotropicVector q
  | none => infinityVector q 1
  | some p => chartVector q 1 p

def pointOfVector (v : IsotropicVector q) : ProjectivePoint q :=
  match (isotropicChartEquiv q).symm v with
  | Sum.inl _ => none
  | Sum.inr (_, p) => some p

def vectorScale (v : IsotropicVector q) : (QuadraticField q)ˣ :=
  match (isotropicChartEquiv q).symm v with
  | Sum.inl s => s
  | Sum.inr (s, _) => s

@[simp] theorem pointOfVector_infinity (s : (QuadraticField q)ˣ) :
    pointOfVector q (infinityVector q s) = none := by
  change (match (isotropicChartEquiv q).symm ((isotropicChartEquiv q) (Sum.inl s)) with
    | Sum.inl _ => none | Sum.inr (_, p) => some p) = none
  rw [Equiv.symm_apply_apply]

@[simp] theorem pointOfVector_chart (s : (QuadraticField q)ˣ) (p : AffineChart q) :
    pointOfVector q (chartVector q s p) = some p := by
  change (match (isotropicChartEquiv q).symm ((isotropicChartEquiv q) (Sum.inr (s, p))) with
    | Sum.inl _ => none | Sum.inr (_, r) => some r) = some p
  rw [Equiv.symm_apply_apply]

@[simp] theorem pointOfVector_representative (p : ProjectivePoint q) :
    pointOfVector q (pointRepresentative q p) = p := by
  cases p <;> simp [pointRepresentative]

theorem scale_representative (v : IsotropicVector q) :
    scaleVector q (vectorScale q v) (pointRepresentative q (pointOfVector q v)) = v := by
  obtain ⟨t, rfl⟩ := isotropicChartMap_surjective q v
  have hi := (isotropicChartEquiv q).symm_apply_apply t
  change (isotropicChartEquiv q).symm (isotropicChartMap q t) = t at hi
  rcases t with s | ⟨s, p⟩
  · simp only [vectorScale, pointOfVector, hi, pointRepresentative]
    exact (scaleVector_infinity q s 1).trans (by simp [isotropicChartMap])
  · simp only [vectorScale, pointOfVector, hi, pointRepresentative]
    exact (scaleVector_chart q s 1 p).trans (by simp [isotropicChartMap])

@[simp] theorem pointOfVector_scale (s : (QuadraticField q)ˣ) (v : IsotropicVector q) :
    pointOfVector q (scaleVector q s v) = pointOfVector q v := by
  obtain ⟨t, rfl⟩ := isotropicChartMap_surjective q v
  rcases t with t | ⟨t, p⟩
  · change pointOfVector q (scaleVector q s (infinityVector q t)) = _
    rw [scaleVector_infinity, pointOfVector_infinity]
    exact (pointOfVector_infinity q t).symm
  · change pointOfVector q (scaleVector q s (chartVector q t p)) = _
    rw [scaleVector_chart, pointOfVector_chart]
    exact (pointOfVector_chart q t p).symm

theorem smul_scaleVector (g : reversingSU3 q) (s : (QuadraticField q)ˣ)
    (v : IsotropicVector q) : g • scaleVector q s v = scaleVector q s (g • v) := by
  apply Subtype.ext
  change g.val.val.mulVec (s.val • v.val) = s.val • g.val.val.mulVec v.val
  exact Matrix.mulVec_smul _ _ _

def pointAct (g : reversingSU3 q) (p : ProjectivePoint q) : ProjectivePoint q :=
  pointOfVector q (g • pointRepresentative q p)

theorem pointOfVector_smul (g : reversingSU3 q) (v : IsotropicVector q) :
    pointOfVector q (g • v) = pointAct q g (pointOfVector q v) := by
  conv_lhs => rw [← scale_representative q v]
  rw [smul_scaleVector, pointOfVector_scale]
  rfl

instance projectiveAction : MulAction (reversingSU3 q) (ProjectivePoint q) where
  smul := pointAct q
  one_smul p := by
    change pointOfVector q ((1 : reversingSU3 q) • pointRepresentative q p) = p
    rw [one_smul, pointOfVector_representative]
  mul_smul g h p := by
    change pointOfVector q ((g * h) • pointRepresentative q p) =
      pointAct q g (pointOfVector q (h • pointRepresentative q p))
    rw [mul_smul, pointOfVector_smul]

theorem projective_smul_def (g : reversingSU3 q) (p : ProjectivePoint q) :
    g • p = pointOfVector q (g • pointRepresentative q p) := rfl

theorem pointOfVector_none_iff (v : IsotropicVector q) :
    pointOfVector q v = none ↔ ∃ s : (QuadraticField q)ˣ, v = infinityVector q s := by
  constructor
  · intro h
    refine ⟨vectorScale q v, ?_⟩
    have he := scale_representative q v
    rw [h] at he
    change scaleVector q (vectorScale q v) (infinityVector q 1) = v at he
    rw [scaleVector_infinity, mul_one] at he
    exact he.symm
  · rintro ⟨s, rfl⟩
    exact pointOfVector_infinity q s

theorem mem_infinity_stabilizer_iff (g : reversingSU3 q) :
    g ∈ MulAction.stabilizer (reversingSU3 q) (none : ProjectivePoint q) ↔
      ∃ s : (QuadraticField q)ˣ, g • infinityVector q 1 = infinityVector q s := by
  change pointOfVector q (g • infinityVector q 1) = none ↔ _
  exact pointOfVector_none_iff q _

end Feit.ConductorWidthUnitaryHeisenberg
