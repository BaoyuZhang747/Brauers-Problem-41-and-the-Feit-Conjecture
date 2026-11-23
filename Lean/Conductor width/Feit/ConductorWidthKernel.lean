import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! A genuine quotient basis supplies the common-kernel tuple required by
the threshold argument. There is no assumed kernel-equality certificate. -/

noncomputable section
namespace Feit.ConductorWidth

theorem exists_forms_kernel_span {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (z : V) (hz : z ≠ 0) :
    ∃ f : Fin (Module.finrank K V - 1) → Module.Dual K V,
      ∀ v : V, (∀ i, f i v = 0) ↔ v ∈ Submodule.span K ({z} : Set V) := by
  let L := Submodule.span K ({z} : Set V)
  have hdim : Module.finrank K (V ⧸ L) = Module.finrank K V - 1 := by
    have h := L.finrank_quotient_add_finrank
    have hL : Module.finrank K L = 1 := finrank_span_singleton hz
    omega
  let b := Module.finBasisOfFinrankEq K (V ⧸ L) hdim
  refine ⟨fun i => (b.coord i).comp L.mkQ, ?_⟩
  intro v
  constructor
  · intro h
    apply (Submodule.Quotient.mk_eq_zero L).mp
    exact b.forall_coord_eq_zero_iff.mp h
  · intro h i
    have hq : L.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero L).mpr h
    change b.coord i (L.mkQ v) = 0
    rw [hq, map_zero]

theorem exists_forms_kernel_pair {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] (z : V) (hz : z ≠ 0) :
    ∃ f : Fin (Module.finrank (ZMod 2) V - 1) → Module.Dual (ZMod 2) V,
      ∀ v : V, (∀ i, f i v = 0) ↔ v = 0 ∨ v = z := by
  obtain ⟨f, hf⟩ := exists_forms_kernel_span (K := ZMod 2) z hz
  refine ⟨f, ?_⟩
  intro v
  rw [hf]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    fin_cases a
    · change (0 : ZMod 2) • z = v at ha
      exact Or.inl (by simpa only [zero_smul] using ha.symm)
    · change (1 : ZMod 2) • z = v at ha
      exact Or.inr (by simpa only [one_smul] using ha.symm)
  · rintro (h | h)
    · rw [h]
      exact Submodule.zero_mem _
    · rw [h]
      exact Submodule.subset_span (Set.mem_singleton z)

end Feit.ConductorWidth
