import Feit.ConductorWidthUnitaryPoints

/-! The normalized projective points identify exactly the nonzero scalar
multiples of isotropic vectors. Fixed points therefore mean literal
eigenlines of the original matrix, not an abstract point action. -/

noncomputable section
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

theorem scaleVector_one (v : IsotropicVector q) : scaleVector q 1 v = v := by
  apply Subtype.ext
  funext i
  exact one_mul _

theorem scaleVector_mul (s t : (QuadraticField q)ˣ) (v : IsotropicVector q) :
    scaleVector q s (scaleVector q t v) = scaleVector q (s * t) v := by
  apply Subtype.ext
  funext i
  exact (mul_assoc _ _ _).symm

theorem pointOfVector_eq_iff (v w : IsotropicVector q) :
    pointOfVector q v = pointOfVector q w ↔
      ∃ s : (QuadraticField q)ˣ, v = scaleVector q s w := by
  constructor
  · intro h
    refine ⟨vectorScale q v * (vectorScale q w)⁻¹, ?_⟩
    calc
      v = scaleVector q (vectorScale q v) (pointRepresentative q (pointOfVector q w)) := by
        rw [← h]
        exact (scale_representative q v).symm
      _ = scaleVector q (vectorScale q v * (vectorScale q w)⁻¹)
          (scaleVector q (vectorScale q w) (pointRepresentative q (pointOfVector q w))) := by
        rw [scaleVector_mul, inv_mul_cancel_right]
      _ = scaleVector q (vectorScale q v * (vectorScale q w)⁻¹) w := by
        rw [scale_representative]
  · rintro ⟨s, rfl⟩
    exact pointOfVector_scale q s w

theorem projective_fix_iff (g : reversingSU3 q) (p : ProjectivePoint q) :
    g • p = p ↔ ∃ s : (QuadraticField q)ˣ,
      g • pointRepresentative q p = scaleVector q s (pointRepresentative q p) := by
  constructor
  · intro h
    apply (pointOfVector_eq_iff q _ _).mp
    rw [pointOfVector_representative]
    exact h
  · intro h
    have he := (pointOfVector_eq_iff q _ _).mpr h
    rw [pointOfVector_representative] at he
    exact he

theorem projective_fix_matrix_iff (g : reversingSU3 q) (p : ProjectivePoint q) :
    g • p = p ↔ ∃ s : (QuadraticField q)ˣ, ∀ i : Fin 3,
      (g.val.val.mulVec (pointRepresentative q p).val) i =
        s.val * (pointRepresentative q p).val i := by
  rw [projective_fix_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun i => congrArg (fun v : IsotropicVector q => v.val i) hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, Subtype.ext (funext hs)⟩

end Feit.ConductorWidthUnitaryHeisenberg
