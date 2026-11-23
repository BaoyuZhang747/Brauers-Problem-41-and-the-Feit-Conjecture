import Feit.ConductorWidthUnitaryPoints
import Feit.ConductorWidthUnitaryStabilizer

/-! Explicit transitivity and two-point transitivity of the original
unitary action on its normalized isotropic projective points. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def zeroChart : AffineChart q := ⟨(0, 0), by simp [-sigma_apply]⟩

theorem heisenberg_fixes_infinity (hq : Admissible q) (u : H q) :
    reversingHeisenberg q hq u • (none : ProjectivePoint q) = none := by
  have h : reversingHeisenberg q hq u • infinityVector q 1 = infinityVector q 1 := by
    change reversingHeisenberg q hq u ∈
      MulAction.stabilizer (reversingSU3 q) (infinityVector q 1)
    rw [reversing_stabilizer_eq_range q hq]
    exact ⟨u, rfl⟩
  change pointOfVector q (reversingHeisenberg q hq u • infinityVector q 1) = none
  rw [h, pointOfVector_infinity]

theorem heisenberg_zero_to_affine (hq : Admissible q) (p : AffineChart q) :
    ∃ u : H q, reversingHeisenberg q hq u • (some (zeroChart q) : ProjectivePoint q) = some p := by
  let r : AffineChart q := ⟨(-frob q p.val.1, p.val.2), by
    simp only [map_neg, frob_frob, mul_neg, neg_neg]
    simpa only [mul_comm, neg_mul] using p.property⟩
  obtain ⟨u, ha, hb⟩ := chart_coordinates q hq r
  change entryA q u = -frob q p.val.1 at ha
  change entryB q u = p.val.2 at hb
  have hv : reversingHeisenberg q hq u • chartVector q 1 (zeroChart q) =
      chartVector q 1 p := by
    apply Subtype.ext
    change (rawMatrix q u).mulVec ![1 * 0, 1 * 0, 1] = ![1 * p.val.2, 1 * p.val.1, 1]
    ext i
    fin_cases i <;> simp [rawMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ha, hb, frob_frob, -sigma_apply]
  refine ⟨u, ?_⟩
  change pointOfVector q (reversingHeisenberg q hq u • chartVector q 1 (zeroChart q)) = some p
  rw [hv, pointOfVector_chart]

theorem heisenberg_affine_transitive (hq : Admissible q) (p r : AffineChart q) :
    ∃ u : H q, reversingHeisenberg q hq u • (some p : ProjectivePoint q) = some r := by
  obtain ⟨u, hu⟩ := heisenberg_zero_to_affine q hq p
  obtain ⟨v, hv⟩ := heisenberg_zero_to_affine q hq r
  refine ⟨v * u⁻¹, ?_⟩
  rw [map_mul, map_inv, mul_smul, ← hu, inv_smul_smul, hv]

theorem exists_projective_base_transporter (hq : Admissible q) (p : ProjectivePoint q) :
    ∃ g : reversingSU3 q, g • (none : ProjectivePoint q) = p := by
  obtain ⟨g, hg⟩ := exists_isotropic_transporter q hq (pointRepresentative q p)
  refine ⟨g, ?_⟩
  change pointOfVector q (g • infinityVector q 1) = p
  rw [hg, pointOfVector_representative]

theorem exists_projective_stabilizer_transporter (hq : Admissible q)
    (p r : ProjectivePoint q) (hp : p ≠ none) (hr : r ≠ none) :
    ∃ g : reversingSU3 q, g • (none : ProjectivePoint q) = none ∧ g • p = r := by
  rcases p with _ | p
  · exact False.elim (hp rfl)
  rcases r with _ | r
  · exact False.elim (hr rfl)
  obtain ⟨u, hu⟩ := heisenberg_affine_transitive q hq p r
  exact ⟨reversingHeisenberg q hq u, heisenberg_fixes_infinity q hq u, hu⟩

theorem exists_projective_two_transporter (hq : Admissible q)
    (a b c d : ProjectivePoint q) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : reversingSU3 q, g • a = c ∧ g • b = d := by
  obtain ⟨u, hu⟩ := exists_projective_base_transporter q hq a
  obtain ⟨v, hv⟩ := exists_projective_base_transporter q hq c
  have hb : u⁻¹ • b ≠ (none : ProjectivePoint q) := by
    intro h
    have he := congrArg (fun x : ProjectivePoint q => u • x) h
    rw [smul_inv_smul, hu] at he
    exact hab he.symm
  have hd : v⁻¹ • d ≠ (none : ProjectivePoint q) := by
    intro h
    have he := congrArg (fun x : ProjectivePoint q => v • x) h
    rw [smul_inv_smul, hv] at he
    exact hcd he.symm
  obtain ⟨k, hk0, hk⟩ := exists_projective_stabilizer_transporter q hq
    (u⁻¹ • b) (v⁻¹ • d) hb hd
  refine ⟨v * k * u⁻¹, ?_, ?_⟩
  · rw [mul_smul, mul_smul, ← hu, inv_smul_smul, hk0, hv]
  · rw [mul_smul, mul_smul, hk, smul_inv_smul]

end Feit.ConductorWidthUnitaryHeisenberg
