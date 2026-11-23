import Feit.RepresentationHomBaseChangeR2
import Mathlib.RepresentationTheory.Irreducible

/-! Nonzero intertwiners descend through the actual finite Hom equations.
Consequently two simple representations over the smaller field cannot
acquire a nonzero mutual Hom after extension unless they were equivalent. -/
noncomputable section
namespace Feit.ScalarExtensionSimpleSupportR12
open Representation

variable {k G V W : Type*} [Field k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (K : Type*) [Field K] [Algebra k K]
  (R : Representation k G V) (S : Representation k G W)

theorem nonzeroHom_of_baseChange
    (h : ∃ f : IntertwiningMap (IntegralReduction.baseChange (k := K) R)
      (IntegralReduction.baseChange (k := K) S), f ≠ 0) :
    ∃ f : IntertwiningMap R S, f ≠ 0 := by
  have hp := (Module.finrank_pos_iff_exists_ne_zero (R := K)
    (M := IntertwiningMap (IntegralReduction.baseChange (k := K) R)
      (IntegralReduction.baseChange (k := K) S))).mpr h
  rw [RepresentationHomBaseChangeR2.finrank_hom_baseChange] at hp
  exact (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := IntertwiningMap R S)).mp hp

theorem simple_equiv_of_baseChange_nonzeroHom
    [IsIrreducible R] [IsIrreducible S]
    (h : ∃ f : IntertwiningMap (IntegralReduction.baseChange (k := K) R)
      (IntegralReduction.baseChange (k := K) S), f ≠ 0) :
    Nonempty (Representation.Equiv R S) := by
  obtain ⟨f, hf⟩ := nonzeroHom_of_baseChange K R S h
  exact ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩

theorem simple_baseChange_hom_eq_zero
    [IsIrreducible R] [IsIrreducible S]
    (h : ¬ Nonempty (Representation.Equiv R S))
    (f : IntertwiningMap (IntegralReduction.baseChange (k := K) R)
      (IntegralReduction.baseChange (k := K) S)) : f = 0 := by
  by_contra hf
  exact h (simple_equiv_of_baseChange_nonzeroHom K R S ⟨f, hf⟩)

end Feit.ScalarExtensionSimpleSupportR12
