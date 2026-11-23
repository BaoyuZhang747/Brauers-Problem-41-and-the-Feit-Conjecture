import Feit.TraceZeroOperatorIndependenceR16
import Feit.HeckePositiveParameterUniquenessR16

/-! A semilinear coefficient action fixing a positive quadratic operator's
line fixes the operator itself. The actual line is derived separately from
lower absolute Schur, not assumed in the final coefficient-average theorem. -/
noncomputable section
namespace Feit.PositiveQuadraticSemilinearR17

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
  (γ : K ≃+* K) (E : V ≃ₛₗ[RingHomClass.toRingHom γ] V)

theorem fixed_of_scalar (T : Module.End K V) (htrace : LinearMap.trace K V T = 0)
    (q : ℚ) (hq : 1 < q)
    (hquad : T ^ 2 = ((q : K) - 1) • T + (q : K) • 1)
    (c : K) (hline : E.conjRingEquiv T = c • T) : E.conjRingEquiv T = T := by
  have hT : T ≠ 0 := by
    intro hz
    have hq0 : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr (lt_trans zero_lt_one hq).ne'
    exact smul_ne_zero hq0 (one_ne_zero : (1 : Module.End K V) ≠ 0)
      (by simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_zero, zero_add]
        using hquad.symm)
  have hind := TraceZeroOperatorIndependenceR16.linearIndependent_one T hT htrace
  have hsmul (a : K) (F : Module.End K V) :
      E.conjRingEquiv (a • F) = γ a • E.conjRingEquiv F :=
    E.conj.map_smulₛₗ a F
  have hquad' := congrArg E.conjRingEquiv hquad
  simp only [map_pow, map_add, hsmul, map_sub, map_ratCast, map_one, hline] at hquad'
  obtain ⟨hc, _⟩ := HeckePositiveParameterUniquenessR16.scalar_and_parameter
    T hind q q hq hq c (by simpa only [pow_two] using hquad)
      (by simpa only [pow_two] using hquad')
  simpa only [hc, one_smul] using hline

end Feit.PositiveQuadraticSemilinearR17
