import Feit.CenteredUnitaryTraceHomR2

/-! Minimal source parameters for the actual signed-unitary staircase trace.
The largest literal string has length ka. A nontrivial lowering operator
exists exactly when ka>=2; both the uniform and unipotent source assumptions
imply this without a separate character or surjectivity hypothesis. -/

namespace Feit.UnitaryStaircaseParametersR3
open UniformStaircaseLengthsR2

theorem contains_nontrivial_iff (k a : ℕ) :
    (∃ i, 2 ≤ lengths k a i) ↔ 2 ≤ k * a := by
  constructor
  · rintro ⟨i, hi⟩
    exact hi.trans (Nat.mul_le_mul_left k (Nat.sub_le a i.val))
  · intro h
    have ha : 0 < a := by
      by_contra ha
      have hz : a = 0 := by omega
      simp [hz] at h
    exact ⟨⟨0, ha⟩, by simpa only [lengths, Nat.sub_zero] using h⟩

theorem unipotent_contains_nontrivial (a : ℕ) (ha : 2 ≤ a) :
    ∃ i, 2 ≤ lengths 1 a i :=
  (contains_nontrivial_iff 1 a).mpr (by simpa using ha)

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

theorem trace_surjective_of_largest (k a : ℕ) (hka : 2 ≤ k * a) :
    Function.Surjective (CenteredUnitaryTraceHomR2.traceHom F K hquad (lengths k a)) :=
  CenteredUnitaryTraceHomR2.traceHom_surjective F K hquad (lengths k a)
    ((contains_nontrivial_iff k a).mpr hka)

/-- The unipotent source uses a,a-1,...,1 and only a>=2 at this step. -/
theorem unipotent_trace_surjective (a : ℕ) (ha : 2 ≤ a) :
    Function.Surjective (CenteredUnitaryTraceHomR2.traceHom F K hquad (lengths 1 a)) :=
  CenteredUnitaryTraceHomR2.traceHom_surjective F K hquad (lengths 1 a)
    (unipotent_contains_nontrivial a ha)

end Feit.UnitaryStaircaseParametersR3
