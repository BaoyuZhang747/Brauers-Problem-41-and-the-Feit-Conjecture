import Feit.TwistedSimpleDegrees
import Feit.TwistedDegreeOne

/-!
# The even-degree obstruction for an abelian two-group

Source: `parts/abelian_two_detector.tex`, lines 98–101. The obstruction being
nontrivial forces every actual simple twisted module to have even dimension.
This combines the derived power-of-two formula with actual cochain extraction.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction

variable {P K : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
variable (M : Type*) [AddCommGroup M] [Module K M]
variable [Module (algebra f hf hn) M] [IsScalarTower K (algebra f hf hn) M]

theorem simple_finrank_even_of_not_coboundary [IsAlgClosed K]
    [IsSimpleModule (algebra f hf hn) M]
    (hP : IsPGroup 2 P) (hchar : ringChar K ≠ 2) (hobs : ¬ IsCoboundary f) :
    Even (Module.finrank K M) := by
  have hchar' := char_not_dvd_card_of_two_group (K := K) hP hchar
  obtain ⟨k, hk⟩ := simple_finrank_is_two_power f hf hn M hchar' hP
  have hk0 : k ≠ 0 := by
    intro h
    apply hobs
    apply isCoboundary_of_module_finrank_one f hf hn M
    simpa [h] using hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [hk, pow_succ]
  exact even_two.mul_left _

/-- An odd-dimensional actual simple module therefore trivializes the factor. -/
theorem isCoboundary_of_simple_finrank_odd [IsAlgClosed K]
    [IsSimpleModule (algebra f hf hn) M]
    (hP : IsPGroup 2 P) (hchar : ringChar K ≠ 2) (hodd : Odd (Module.finrank K M)) :
    IsCoboundary f := by
  by_contra hobs
  exact (Nat.not_even_iff_odd.mpr hodd)
    (simple_finrank_even_of_not_coboundary f hf hn M hP hchar hobs)

end Feit.TwistedGroupAlgebra
