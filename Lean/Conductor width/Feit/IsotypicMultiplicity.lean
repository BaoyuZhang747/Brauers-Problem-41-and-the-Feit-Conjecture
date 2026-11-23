import Feit.SemisimpleMultiplicity
import Mathlib.RingTheory.SimpleModule.Isotypic

/-! Actual Jordan–Hölder multiplicity is concentrated in the corresponding
isotypic component of a semisimple module. In particular, a component
equivalent to one copy of the prescribed simple module has coefficient one. -/

noncomputable section
namespace Feit.CompositionMultiplicity

universe u
variable {R : Type u} [Ring R]
  (T M : Type u) [AddCommGroup T] [Module R T] [IsSimpleModule R T]
  [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
  [IsSemisimpleModule R M]

theorem multiplicity_eq_isotypic :
    multiplicity (R := R) T M =
      multiplicity (R := R) T (isotypicComponent R M T) := by
  let C := isotypicComponent R M T
  obtain ⟨Q, hQ⟩ := exists_isCompl C
  have hzero : ∀ f : T →ₗ[R] Q, f = 0 := by
    intro f
    by_contra hf
    let j : T →ₗ[R] M := Q.subtype.comp f
    have hj : Function.Injective j :=
      Q.injective_subtype.comp (f.injective_or_eq_zero.resolve_right hf)
    have hC : j.range ≤ C := le_sSup ⟨(LinearEquiv.ofInjective j hj).symm⟩
    have hQ' : j.range ≤ Q := by
      rintro x ⟨t, rfl⟩
      exact (f t).property
    have hz : j = 0 := LinearMap.range_eq_bot.mp
      (le_bot_iff.mp ((le_inf hC hQ').trans hQ.inf_eq_bot.le))
    apply hf
    ext t
    exact LinearMap.congr_fun hz t
  have hm : multiplicity (R := R) T Q = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨f, hf⟩ := nonzeroHom_of_positive_multiplicity T h
    exact hf (hzero f)
  rw [multiplicity_submodule_quotient T C,
    multiplicity_equiv T (C.quotientEquivOfIsCompl Q hQ), hm, add_zero]

theorem multiplicity_eq_one_of_isotypic_equiv
    (e : isotypicComponent R M T ≃ₗ[R] T) : multiplicity (R := R) T M = 1 := by
  rw [multiplicity_eq_isotypic T M, multiplicity_equiv T e, multiplicity_self]

end Feit.CompositionMultiplicity
