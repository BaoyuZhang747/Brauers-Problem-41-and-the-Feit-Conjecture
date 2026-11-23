import Feit.WeightedZeroGradeBlocksR3
import Feit.IntegerWeightCocharacterR3
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The units of the actual degree-zero matrix algebra are exactly the
invertible ambient matrices supported on equal weights. Their explicit product
of general linear groups embedding is the same block insertion as the algebra
map. Over an infinite field this is also exactly the pointwise centralizer of
the integer-weight cocharacter. No algebraic-group structure is inferred. -/

noncomputable section
namespace Feit.WeightedZeroGradeUnitsR3
open MatrixWeightTracePairingR2 WeightedZeroGradeBlocksR3
open GradedMatrixDatumActionR3 IntegerWeightCocharacterR3

variable {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℤ) (K : Type*) [Field K]

theorem inverse_mem_zeroGrade (u : (Matrix n n K)ˣ)
    (hu : u.val ∈ zeroGrade w K) : (u⁻¹).val ∈ zeroGrade w K := by
  apply (commutes_projectors_iff_grade_zero K n w (u⁻¹).val).mp
  intro a
  exact Commute.units_inv_left
    ((commutes_projectors_iff_grade_zero K n w u.val).mpr hu a)

/-- The literal subgroup of ambient matrix units supported in degree zero. -/
def degreeZeroUnits : Subgroup (Matrix n n K)ˣ where
  carrier := {u | u.val ∈ zeroGrade w K}
  one_mem' := (zeroGrade w K).one_mem
  mul_mem' hu hv := (zeroGrade w K).mul_mem hu hv
  inv_mem' := inverse_mem_zeroGrade w K _

@[simp] theorem mem_degreeZeroUnits (u : (Matrix n n K)ˣ) :
    u ∈ degreeZeroUnits w K ↔ u.val ∈ grade K w 0 := Iff.rfl

/-- No inverse-closure premise: it is proved from the actual weight projectors. -/
def algebraUnitsEquiv : (zeroGrade w K)ˣ ≃* degreeZeroUnits w K where
  toFun u := ⟨Units.map (zeroGrade w K).val.toMonoidHom u, u.val.property⟩
  invFun u :=
    { val := ⟨u.val.val, u.property⟩
      inv := ⟨(u.val⁻¹).val, inverse_mem_zeroGrade w K u.val u.property⟩
      val_inv := Subtype.ext (Units.mul_inv u.val)
      inv_val := Subtype.ext (Units.inv_mul u.val) }
  left_inv u := Units.ext (Subtype.ext rfl)
  right_inv u := Subtype.ext (Units.ext rfl)
  map_mul' u v := Subtype.ext (Units.ext rfl)

/-- Actual GL groups of the equal-weight coordinate spaces. -/
abbrev BlockGL := ∀ a : Weight w, Matrix.GeneralLinearGroup (Fiber w a) K

def blockAlgebraUnitsEquiv : BlockGL w K ≃* (zeroGrade w K)ˣ :=
  MulEquiv.piUnits.symm.trans (Units.mapEquiv (blockEquiv w K).toMulEquiv)

/-- Exact product-of-GL parametrization of the actual degree-zero subgroup. -/
def blockUnitsEquiv : BlockGL w K ≃* degreeZeroUnits w K :=
  (blockAlgebraUnitsEquiv w K).trans (algebraUnitsEquiv w K)

/-- The literal block-diagonal embedding into the original matrix unit group. -/
def blockUnitEmbedding : BlockGL w K →* (Matrix n n K)ˣ :=
  (degreeZeroUnits w K).subtype.comp (blockUnitsEquiv w K).toMonoidHom

@[simp] theorem blockUnitEmbedding_val (u : BlockGL w K) :
    (blockUnitEmbedding w K u).val =
      blockEmbedding w K (fun a => (u a).val) := rfl

@[simp] theorem blockUnitEmbedding_fiber (u : BlockGL w K)
    (a : Weight w) (i j : Fiber w a) :
    (blockUnitEmbedding w K u).val i.val j.val = (u a).val i j := by
  rw [blockUnitEmbedding_val, blockEmbedding_fiber]

theorem blockUnitEmbedding_injective : Function.Injective (blockUnitEmbedding w K) :=
  Subtype.val_injective.comp (blockUnitsEquiv w K).injective

theorem mem_range_blockUnitEmbedding (u : (Matrix n n K)ˣ) :
    u ∈ (blockUnitEmbedding w K).range ↔ u.val ∈ grade K w 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (blockUnitsEquiv w K v).property
  · intro hu
    obtain ⟨v, hv⟩ := (blockUnitsEquiv w K).surjective ⟨u, hu⟩
    exact ⟨v, congrArg Subtype.val hv⟩

theorem range_blockUnitEmbedding :
    (blockUnitEmbedding w K).range = degreeZeroUnits w K := by
  ext u
  exact mem_range_blockUnitEmbedding w K u

/-- The actual group centralizer on all field-unit points, with the necessary
infinite-field hypothesis that distinguishes integer weights. -/
theorem mem_range_iff_commutes_cocharacter [Infinite K] (u : (Matrix n n K)ˣ) :
    u ∈ (blockUnitEmbedding w K).range ↔
      ∀ t : Kˣ, u * cocharacter K w t = cocharacter K w t * u := by
  rw [mem_range_blockUnitEmbedding, ← commutes_cocharacter_iff_grade_zero K w u.val]
  exact ⟨fun h t => Units.ext (h t), fun h t => congrArg Units.val (h t)⟩

end Feit.WeightedZeroGradeUnitsR3
