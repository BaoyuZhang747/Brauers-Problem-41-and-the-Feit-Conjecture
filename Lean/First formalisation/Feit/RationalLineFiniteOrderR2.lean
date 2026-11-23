import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-! The unnumbered rational-line trace observation after the allocation-average
lemma (selector_sample.tex). An actual finite-order operator on a rational
one-dimensional vector space has trace 1 or -1. This does not construct a
branching space or supply its one-dimensionality or rational structure. -/

noncomputable section
namespace Feit.RationalLineFiniteOrderR2

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [FiniteDimensional ℚ V] in
theorem scalar_of_finrank_one (hV : Module.finrank ℚ V = 1) (f : Module.End ℚ V) :
    ∃ a : ℚ, f = a • (1 : Module.End ℚ V) := by
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV]; decide)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hV (f v)
  refine ⟨a, ?_⟩
  ext w
  obtain ⟨b, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hV w
  simp only [map_smul, ← ha, LinearMap.smul_apply, Module.End.one_apply]

theorem trace_eq_one_or_neg_one (hV : Module.finrank ℚ V = 1)
    (f : Module.End ℚ V) {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    LinearMap.trace ℚ V f = 1 ∨ LinearMap.trace ℚ V f = -1 := by
  obtain ⟨a, rfl⟩ := scalar_of_finrank_one hV f
  have ha : a ^ n = 1 := by
    have h := congrArg (LinearMap.trace ℚ V) hf
    simpa [smul_pow, hV] using h
  have hsign := (pow_eq_one_iff_of_ne_zero hn).mp ha
  simpa [hV] using hsign.imp_right And.left

end Feit.RationalLineFiniteOrderR2
