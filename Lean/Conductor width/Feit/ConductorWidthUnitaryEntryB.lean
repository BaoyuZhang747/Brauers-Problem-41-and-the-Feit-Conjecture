import Feit.ConductorWidthUnitaryChart
import Feit.SignedHermitianCoefficientRatiosR3

/-! Every scalar of the actual quadratic field occurs as the upper-right
entry of a genuine Heisenberg matrix. Norm solvability is derived from
finite-field norm surjectivity, not supplied as an input. -/

noncomputable section
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

theorem exists_norm_of_fixed (c : QuadraticField q) (hc : frob q c = c) :
    ∃ a : QuadraticField q, frob q a * a = c := by
  by_cases hzero : c = 0
  · exact ⟨0, by simp [hzero]⟩
  · obtain ⟨a, ha⟩ := SignedHermitianCoefficientRatiosR3.exists_norm_unit
      (ZMod q) (QuadraticField q) (quadratic_degree q) c hzero hc
    exact ⟨a, ha⟩

theorem entryB_surjective (hq : Admissible q) : Function.Surjective (entryB q) := by
  intro b
  have hfixed : frob q (-(b + frob q b)) = -(b + frob q b) := by
    rw [map_neg, map_add, frob_frob]
    ring
  obtain ⟨a, ha⟩ := exists_norm_of_fixed q (-(b + frob q b)) hfixed
  have hchart : b + frob q b = -a * frob q a := by
    linear_combination ha
  obtain ⟨u, _, hu⟩ := chart_coordinates q hq (⟨(a, b), hchart⟩ : AffineChart q)
  exact ⟨u, hu⟩

end Feit.ConductorWidthUnitaryHeisenberg
