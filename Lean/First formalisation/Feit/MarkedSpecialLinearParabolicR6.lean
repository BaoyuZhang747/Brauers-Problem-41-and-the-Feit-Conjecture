import Feit.MarkedLinearRadicalNormalizerR6

/-! Restrict the actual marked Levi projection to SL.  The resulting
parabolic is literally M U, with M=L∩SL and the same identity-block radical. -/

noncomputable section
namespace Feit.MarkedSpecialLinearParabolicR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearRadicalNormalizerR6

variable (K : Type*) [Field K] (l v : ℕ)

def upperInclusion : specialParabolic K l v →* parabolic K l v where
  toFun g := ⟨Matrix.SpecialLinearGroup.toGL g.val, g.property⟩
  map_one' := Subtype.ext (map_one Matrix.SpecialLinearGroup.toGL)
  map_mul' g h := Subtype.ext (map_mul Matrix.SpecialLinearGroup.toGL g.val h.val)

def specialLeviProjection : specialParabolic K l v →* specialLevi K l v where
  toFun g := ⟨⟨(leviProjection K l v (upperInclusion K l v g)).val.val, by
    have h := leviProjection_det K l v (upperInclusion K l v g)
    rw [show (upperInclusion K l v g).val = Matrix.SpecialLinearGroup.toGL g.val from rfl,
      GeneralLinearDeterminantQuotientR3.determinant_toGL] at h
    exact congrArg Units.val h⟩, by
    exact (leviProjection K l v (upperInclusion K l v g)).property⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : levi K l v => t.val.val)
      (map_one ((leviProjection K l v).comp (upperInclusion K l v)))
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : levi K l v => t.val.val)
      (map_mul ((leviProjection K l v).comp (upperInclusion K l v)) g h)

@[simp] theorem specialLeviProjection_val (g : specialParabolic K l v) :
    (specialLeviProjection K l v g).val.val =
      diagonalPart K l v (g.val : Matrix (Index l v) (Index l v) K) := rfl

def specialLeviInclusion : specialLevi K l v →* specialParabolic K l v :=
  Subgroup.inclusion (fun _ h => levi_le_parabolic K l v h)

@[simp] theorem specialLeviProjection_inclusion (g : specialLevi K l v) :
    specialLeviProjection K l v (specialLeviInclusion K l v g) = g := by
  apply Subtype.ext
  apply Subtype.ext
  let t : levi K l v := ⟨Matrix.SpecialLinearGroup.toGL g.val, g.property⟩
  exact congrArg (fun a : levi K l v => a.val.val) (leviProjection_inclusion K l v t)

theorem specialLeviProjection_surjective : Function.Surjective (specialLeviProjection K l v) :=
  fun g => ⟨specialLeviInclusion K l v g, specialLeviProjection_inclusion K l v g⟩

theorem specialRadical_le_parabolic : specialRadical K l v ≤ specialParabolic K l v :=
  fun _ h => unipotentRadical_le_parabolic K l v h

theorem specialRadical_eq_kernel :
    (specialRadical K l v).subgroupOf (specialParabolic K l v) =
      (specialLeviProjection K l v).ker := by
  ext g
  constructor
  · intro hg
    apply Subtype.ext
    apply Subtype.ext
    exact ((mem_unipotentRadical_iff K l v (Matrix.SpecialLinearGroup.toGL g.val)).mp hg).2
  · intro hg
    apply (mem_unipotentRadical_iff K l v (Matrix.SpecialLinearGroup.toGL g.val)).mpr
    refine ⟨g.property, ?_⟩
    exact congrArg (fun a : specialLevi K l v => a.val.val) hg

instance specialRadical_normal_in_parabolic :
    ((specialRadical K l v).subgroupOf (specialParabolic K l v)).Normal := by
  rw [specialRadical_eq_kernel]
  infer_instance

theorem exists_specialLevi_radical_factor (g : specialParabolic K l v) :
    ∃ (m : specialLevi K l v) (u : specialRadical K l v), g.val = m.val * u.val := by
  let m := specialLeviProjection K l v g
  let u := (specialLeviInclusion K l v m)⁻¹ * g
  have hu : u ∈ (specialLeviProjection K l v).ker := by
    change specialLeviProjection K l v ((specialLeviInclusion K l v m)⁻¹ * g) = 1
    rw [map_mul, map_inv, specialLeviProjection_inclusion]
    exact inv_mul_cancel _
  have hu' : u.val ∈ specialRadical K l v := by
    change u ∈ (specialRadical K l v).subgroupOf (specialParabolic K l v)
    rw [specialRadical_eq_kernel]
    exact hu
  refine ⟨m, ⟨u.val, hu'⟩, ?_⟩
  change g.val = m.val * (m.val⁻¹ * g.val)
  group

end Feit.MarkedSpecialLinearParabolicR6
