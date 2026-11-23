import Feit.SourceCycleScalarInvarianceR7
import Feit.ProjectiveDiagonalCentralizerR6

/-! Two actual inverse-Frobenius-fixed diagonal lifts of the same PGL
parameter differ by a degree-one rational scalar. Their SAME-psi cycle
products agree on determinant-one primal tuples. No supplied scalar,
toral character equality, or published toral evaluation input is used. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.SourceCycleProjectiveInvarianceR7
open Matrix FiniteTorusCharacterFourierR3 ProjectiveDiagonalCentralizerR6
open SourceCycleScalarInvarianceR7

variable (I : Type*) [Fintype I] [Nonempty I]
  (v : Equiv.Perm I) (Q : ℤ) (L : Type*) [Field L]
  (φ : MulAut Lˣ) (hφ : ∀ x, φ x = x ^ Q)

include hφ in
theorem exists_fixed_scalar (s t : I → Lˣ)
    (hs : ∀ i, s (v i) ^ Q = s i) (ht : ∀ i, t (v i) ^ Q = t i)
    (he : ProjGenLinGroup.mk (diagonalUnit L I s) =
      ProjGenLinGroup.mk (diagonalUnit L I t)) :
    ∃ c : fixedTorus φ 1, ∀ i, t i = c.val * s i := by
  obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have htuple : ∀ i, t i = c * s i := by
    intro i
    apply Units.ext
    have hx := congrArg (fun g : GeneralLinearGroup I L => g.val i i) hc
    simpa only [Units.val_mul, diagonalUnit, GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      mul_comm] using hx.symm
  obtain ⟨i⟩ := ‹Nonempty I›
  have hp : c ^ Q = c := by
    have hx := ht i
    rw [htuple (v i), mul_zpow, hs, htuple i] at hx
    exact mul_right_cancel hx
  refine ⟨⟨c, ?_⟩, htuple⟩
  change φ^[1] c = c
  simpa only [Function.iterate_one, hφ] using hp

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p) (hQ : (Q : L) = 0)

theorem cycleProduct_eq_of_projective (s t : I → Lˣ)
    (hs : ∀ i, s (v i) ^ Q = s i) (ht : ∀ i, t (v i) ^ Q = t i)
    (he : ProjGenLinGroup.mk (diagonalUnit L I s) =
      ProjGenLinGroup.mk (diagonalUnit L I t))
    (u : I → Lˣ) (hu : ∀ i, u (v i) = u i ^ Q) (hdet : (∏ i, u i) = 1) :
    cycleProduct I v Q L φ hφ F p ψ hQ t ht u hu =
      cycleProduct I v Q L φ hφ F p ψ hQ s hs u hu := by
  obtain ⟨c, hc⟩ := exists_fixed_scalar I v Q L φ hφ s t hs ht he
  have hfun : t = fun i => c.val * s i := funext hc
  subst t
  exact cycleProduct_scalar_invariant I v Q L φ hφ F p ψ hQ c s hs u hu hdet

end Feit.SourceCycleProjectiveInvarianceR7
