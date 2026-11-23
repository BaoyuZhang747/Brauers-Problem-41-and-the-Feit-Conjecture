import Feit.MarkedLinearParabolicProperR6

/-! The actual block diagonal projection of the marked GL flag parabolic.
Its kernel consists precisely of identity diagonal blocks.  Both the kernel
and the Levi are subgroups of the original matrix group. -/

noncomputable section
namespace Feit.MarkedLinearParabolicProjectionR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6

variable (K : Type*) [Field K] (l v : ℕ)

def diagonalPart (A : Matrix (Index l v) (Index l v) K) : Matrix (Index l v) (Index l v) K :=
  fun i j => if block l v i = block l v j then A i j else 0

@[simp] theorem diagonalPart_one : diagonalPart K l v 1 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [diagonalPart]
  · simp [diagonalPart, Matrix.one_apply, hij]

theorem diagonalPart_upper (A : Matrix (Index l v) (Index l v) K) :
    (diagonalPart K l v A).BlockTriangular (block l v) := by
  intro i j hij
  simp [diagonalPart, ne_of_gt hij]

theorem diagonalPart_mul (A B : Matrix (Index l v) (Index l v) K)
    (hA : A.BlockTriangular (block l v)) (hB : B.BlockTriangular (block l v)) :
    diagonalPart K l v (A * B) = diagonalPart K l v A * diagonalPart K l v B := by
  ext i j
  by_cases hij : block l v i = block l v j
  · simp only [diagonalPart, hij, if_true, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hik : block l v i = block l v k
    · have hkj := hik.symm.trans hij
      simp [hik, hkj]
    · rcases lt_or_gt_of_ne hik with hiklt | hikgt
      · have hzero := hB (hij ▸ hiklt)
        simp [hik, hzero]
      · have hzero := hA hikgt
        simp [hik, hzero]
  · simp only [diagonalPart, hij, if_false, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hik : block l v i = block l v k
    · have hkj : block l v k ≠ block l v j := fun h => hij (hik.trans h)
      simp [hkj]
    · simp [hik]

def diagonalMatrixHom : parabolic K l v →* Matrix (Index l v) (Index l v) K where
  toFun g := diagonalPart K l v g.val.val
  map_one' := diagonalPart_one K l v
  map_mul' g h := diagonalPart_mul K l v g.val.val h.val.val g.property h.property

def leviProjection : parabolic K l v →* levi K l v where
  toFun g := ⟨(diagonalMatrixHom K l v).toHomUnits g, by
    apply (mem_levi_iff K l v _).mpr
    intro i j hij
    change (diagonalPart K l v g.val.val) i j = 0
    simp [diagonalPart, hij]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' g h := by apply Subtype.ext; exact map_mul _ g h

@[simp] theorem leviProjection_val (g : parabolic K l v) :
    (leviProjection K l v g).val.val = diagonalPart K l v g.val.val := rfl

def leviInclusion : levi K l v →* parabolic K l v :=
  Subgroup.inclusion (levi_le_parabolic K l v)

@[simp] theorem leviProjection_inclusion (g : levi K l v) :
    leviProjection K l v (leviInclusion K l v g) = g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (if block l v i = block l v j then g.val.val i j else 0) = g.val.val i j
  by_cases hij : block l v i = block l v j
  · simp [hij]
  · simp [hij, (mem_levi_iff K l v g.val).mp g.property i j hij]

theorem leviProjection_surjective : Function.Surjective (leviProjection K l v) :=
  fun g => ⟨leviInclusion K l v g, leviProjection_inclusion K l v g⟩

theorem diagonalPart_det (A : Matrix (Index l v) (Index l v) K)
    (hA : A.BlockTriangular (block l v)) : (diagonalPart K l v A).det = A.det := by
  rw [(diagonalPart_upper K l v A).det, hA.det]
  apply Finset.prod_congr rfl
  intro a ha
  congr 1
  ext i j
  change (if block l v i.val = block l v j.val then A i.val j.val else 0) = A i.val j.val
  simp [i.property, j.property]

@[simp] theorem leviProjection_det (g : parabolic K l v) :
    Matrix.GeneralLinearGroup.det (leviProjection K l v g).val =
      Matrix.GeneralLinearGroup.det g.val := by
  apply Units.ext
  exact diagonalPart_det K l v g.val.val g.property

def radicalInParabolic : Subgroup (parabolic K l v) := (leviProjection K l v).ker

instance radicalInParabolic_normal : (radicalInParabolic K l v).Normal := by
  unfold radicalInParabolic
  infer_instance

def unipotentRadical : Subgroup (ambient K l v) :=
  (radicalInParabolic K l v).map (parabolic K l v).subtype

theorem mem_radicalInParabolic_iff (g : parabolic K l v) :
    g ∈ radicalInParabolic K l v ↔ diagonalPart K l v g.val.val = 1 := by
  constructor
  · intro hg
    exact congrArg (fun t : levi K l v => t.val.val) hg
  · intro hg
    apply Subtype.ext
    exact Units.ext hg

theorem mem_unipotentRadical_iff (g : ambient K l v) :
    g ∈ unipotentRadical K l v ↔ g ∈ parabolic K l v ∧ diagonalPart K l v g.val = 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, (mem_radicalInParabolic_iff K l v u).mp hu⟩
  · rintro ⟨hg, hu⟩
    exact ⟨⟨g, hg⟩, (mem_radicalInParabolic_iff K l v ⟨g, hg⟩).mpr hu, rfl⟩

theorem unipotentRadical_le_parabolic : unipotentRadical K l v ≤ parabolic K l v :=
  fun g hg => ((mem_unipotentRadical_iff K l v g).mp hg).1

theorem unipotentRadical_det (g : ambient K l v) (hg : g ∈ unipotentRadical K l v) :
    Matrix.GeneralLinearGroup.det g = 1 := by
  obtain ⟨hp, hu⟩ := (mem_unipotentRadical_iff K l v g).mp hg
  apply Units.ext
  change g.val.det = 1
  rw [← diagonalPart_det K l v g.val hp, hu, Matrix.det_one]

theorem unipotentRadical_le_specialImage :
    unipotentRadical K l v ≤ GeneralLinearDeterminantQuotientR3.specialImage K (Index l v) := by
  rw [← GeneralLinearDeterminantQuotientR3.determinant_ker]
  exact unipotentRadical_det K l v

theorem exists_levi_radical_factor (g : parabolic K l v) :
    ∃ (t : levi K l v) (u : radicalInParabolic K l v), g.val = t.val * u.val.val := by
  let t := leviProjection K l v g
  let u := (leviInclusion K l v t)⁻¹ * g
  have hu : u ∈ radicalInParabolic K l v := by
    change leviProjection K l v ((leviInclusion K l v t)⁻¹ * g) = 1
    rw [map_mul, map_inv, leviProjection_inclusion]
    exact inv_mul_cancel _
  refine ⟨t, ⟨u, hu⟩, ?_⟩
  change g.val = t.val * (t.val⁻¹ * g.val)
  group

end Feit.MarkedLinearParabolicProjectionR6
