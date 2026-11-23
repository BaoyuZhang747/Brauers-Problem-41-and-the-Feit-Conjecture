import Feit.ConductorWidthUnitaryRootH
import Feit.ConductorWidthUnitaryStabilizer

/-! Explicit chart transporters using the actual Heisenberg group. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2
variable (q : ℕ) [Fact q.Prime]

def lastVector (s : (QuadraticField q)ˣ) : IsotropicVector q :=
  ⟨![0, 0, s.val], by
    constructor
    · intro h
      exact s.ne_zero (by simpa using congrFun h 2)
    · simp [hermitianValue, -sigma_apply]⟩

theorem upper_chart_transporter (hq : Admissible q)
    (s : (QuadraticField q)ˣ) (p : AffineChart q) :
    ∃ u : H q, reversingHeisenberg q hq u • lastVector q s = chartVector q s p := by
  let r : AffineChart q := ⟨(-frob q p.val.1, p.val.2), by
    simp only [map_neg, frob_frob, neg_mul, mul_neg, neg_neg]
    simpa only [mul_comm, neg_mul] using p.property⟩
  obtain ⟨u, ha, hb⟩ := chart_coordinates q hq r
  refine ⟨u, ?_⟩
  change entryA q u = -frob q p.val.1 at ha
  change entryB q u = p.val.2 at hb
  apply Subtype.ext
  change (rawMatrix q u).mulVec ![0, 0, s.val] =
    ![s.val * p.val.2, s.val * p.val.1, s.val]
  ext i
  fin_cases i <;>
    simp [rawMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ha, hb, frob_frob, -sigma_apply] <;> ring

theorem upper_transporter_last (hq : Admissible q)
    (v : IsotropicVector q) (hv : v.val 2 ≠ 0) :
    ∃ u : H q, reversingHeisenberg q hq u •
      lastVector q (Units.mk0 (v.val 2) hv) = v := by
  obtain ⟨p, rfl⟩ := isotropicChartMap_surjective q v
  rcases p with s | ⟨s, p⟩
  · exact False.elim (hv rfl)
  · have he : Units.mk0 ((chartVector q s p).val 2) hv = s := Units.ext rfl
    change ∃ u : H q, reversingHeisenberg q hq u •
      lastVector q (Units.mk0 ((chartVector q s p).val 2) hv) = chartVector q s p
    rw [he]
    exact upper_chart_transporter q hq s p

theorem lower_heisenberg_first (hq : Admissible q) (u : H q) :
    ((weylElement q * reversingHeisenberg q hq u * (weylElement q)⁻¹) •
      infinityVector q 1).val = ![1, frob q (entryA q u), entryB q u] := by
  change ((weylUnit q).val * rawMatrix q u * (weylUnit q).inv).mulVec
    ![1, 0, 0] = _
  ext i
  fin_cases i <;>
    simp [weylUnit, weylMatrix, rawMatrix, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three, -sigma_apply]

theorem longWeyl_last (hq : Admissible q) (s : (QuadraticField q)ˣ) :
    (longWeyl q hq • lastVector q s).val = ![anti q * s.val, 0, 0] := by
  change (longWeyl q hq).val.val.mulVec ![0, 0, s.val] = _
  rw [longWeyl_matrix]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem longWeyl_first (hq : Admissible q) (s : (QuadraticField q)ˣ) :
    (longWeyl q hq • infinityVector q s).val = ![0, 0, -(anti q)⁻¹ * s.val] := by
  change (longWeyl q hq).val.val.mulVec ![s.val, 0, 0] = _
  rw [longWeyl_matrix]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Feit.ConductorWidthUnitaryHeisenberg
