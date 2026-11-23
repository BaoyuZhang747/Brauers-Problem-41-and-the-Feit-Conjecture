import Feit.CarterHeckeWordSpanningR18
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Algebraic conversion and faithful evaluation using the existing
additive-monoid structure, without selecting a second ring structure. -/
noncomputable section
namespace Feit.HeckeEvaluationAlgebraR18

theorem quadratic_relation {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (a : B) (q : R) (h : a * a = (q - 1) • a + q • (1 : B)) :
    (a - algebraMap R B q) * (a + 1) = 0 := by
  have hh : a * a = (algebraMap R B q - 1) * a + algebraMap R B q := by
    simpa only [Algebra.smul_def, map_sub, map_one, mul_one] using h
  calc
    _ = a * a - ((algebraMap R B q - 1) * a + algebraMap R B q) := by
      simp only [sub_mul, mul_add, mul_one, one_mul]
      abel
    _ = 0 := sub_eq_zero.mpr hh

theorem injective_of_span {R M N ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (v : ι → M)
    (hspan : Submodule.span R (Set.range v) = ⊤)
    (hli : LinearIndependent R (f ∘ v)) : Function.Injective f := by
  intro x y hxy
  have hs := (_root_.span_range_eq_top_iff_surjective_finsuppLinearCombination
    (R := R) (v := v)).mp hspan
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  apply congrArg (Finsupp.linearCombination R v)
  apply hli.finsuppLinearCombination_injective
  simpa only [Finsupp.apply_linearCombination] using hxy

end Feit.HeckeEvaluationAlgebraR18
