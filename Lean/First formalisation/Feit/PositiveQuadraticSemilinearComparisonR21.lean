import Feit.PositiveQuadraticSemilinearR17

/-! Positive quadratic uniqueness for a semilinear equivalence between two
possibly different carriers. The line scalar and target independence are
explicit here; the original supported-operator consumer derives both. -/
noncomputable section
namespace Feit.PositiveQuadraticSemilinearComparisonR21

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K V W : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (γ : K ≃+* K) (E : V ≃ₛₗ[RingHomClass.toRingHom γ] W)

theorem conjugate_eq_of_scalar (S : Module.End K V) (T : Module.End K W)
    (hind : LinearIndependent K ![T, (1 : Module.End K W)])
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hquad₁ : S ^ 2 = ((q₁ : K) - 1) • S + (q₁ : K) • 1)
    (hquad₂ : T ^ 2 = ((q₂ : K) - 1) • T + (q₂ : K) • 1)
    (c : K) (hline : E.conjRingEquiv S = c • T) :
    E.conjRingEquiv S = T ∧ q₁ = q₂ := by
  have hsmul (a : K) (F : Module.End K V) :
      E.conjRingEquiv (a • F) = γ a • E.conjRingEquiv F :=
    E.conj.map_smulₛₗ a F
  have hquad' : (E.conjRingEquiv S) ^ 2 =
      ((q₁ : K) - 1) • E.conjRingEquiv S + (q₁ : K) • 1 := by
    calc
      _ = E.conjRingEquiv (S ^ 2) := (map_pow E.conjRingEquiv S 2).symm
      _ = E.conjRingEquiv (((q₁ : K) - 1) • S + (q₁ : K) • 1) :=
        congrArg E.conjRingEquiv hquad₁
      _ = γ ((q₁ : K) - 1) • E.conjRingEquiv S + γ (q₁ : K) • 1 := by
        rw [map_add, hsmul ((q₁ : K) - 1) S,
          hsmul (q₁ : K) (1 : Module.End K V), map_one]
      _ = _ := by rw [map_sub, map_ratCast, map_one]
  rw [hline] at hquad'
  obtain ⟨hc, hq⟩ := HeckePositiveParameterUniquenessR16.scalar_and_parameter
    T hind q₁ q₂ hq₁ hq₂ c
      (by simpa only [pow_two] using hquad₂)
      (by simpa only [pow_two] using hquad')
  exact ⟨by simpa only [hc, one_smul] using hline, hq⟩

end Feit.PositiveQuadraticSemilinearComparisonR21
