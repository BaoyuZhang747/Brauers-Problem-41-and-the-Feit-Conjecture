import Feit.CoefficientBasisTraceR13

/-! A nonzero operator of trace zero is independent of the identity in
characteristic zero on a nontrivial finite-dimensional space. -/
noncomputable section
namespace Feit.TraceZeroOperatorIndependenceR16

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

theorem linearIndependent_one (T : Module.End K V) (hT : T ≠ 0)
    (htrace : LinearMap.trace K V T = 0) :
    LinearIndependent K ![T, (1 : Module.End K V)] := by
  apply (LinearIndependent.pair_iff' hT).2
  intro a ha
  have ht := congrArg (LinearMap.trace K V) ha
  rw [map_smul, htrace, smul_zero, LinearMap.trace_one] at ht
  have hd : (Module.finrank K V : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := V)).ne'
  exact hd ht.symm

end Feit.TraceZeroOperatorIndependenceR16
