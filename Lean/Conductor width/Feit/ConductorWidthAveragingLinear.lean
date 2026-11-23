import Feit.ConductorWidthAveragingSubgroups
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Detect a finite set of nonzero vectors by a short tuple of linear forms. -/

noncomputable section
namespace Feit.ConductorWidth

open scoped Classical

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]

private instance finiteDual : Finite (Module.Dual K V) :=
  Finite.of_injective (fun f : Module.Dual K V => (f : V → K)) DFunLike.coe_injective

private def vanishingForms (v : V) : AddSubgroup (Module.Dual K V) :=
  (LinearMap.ker (Module.Dual.eval K V v)).toAddSubgroup

private theorem vanishingForms_proper {v : V} (hv : v ≠ 0) :
    vanishingForms (K := K) v ≠ ⊤ := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hv
  intro htop
  have hmem : f ∈ vanishingForms (K := K) v := by rw [htop]; exact AddSubgroup.mem_top f
  change f v = 0 at hmem
  exact one_ne_zero (hf.symm.trans hmem)

theorem cover_nonzero_vectors (s : Finset V) (hs : 0 ∉ s) :
    ∃ n : ℕ, ∃ f : Fin n → Module.Dual K V, n ≤ Nat.log2 (s.card + 1) ∧
      ∀ v ∈ s, ∃ i : Fin n, f i v ≠ 0 := by
  have hproper (v : V) (hv : v ∈ s) : vanishingForms (K := K) v ≠ ⊤ :=
    vanishingForms_proper (fun h => hs (h ▸ hv))
  exact cover_proper_addSubgroups_tuple s (vanishingForms (K := K)) hproper

theorem cover_nonzero_vectors_below_power (s : Finset V) (hs : 0 ∉ s)
    {k : ℕ} (hcard : s.card < 2 ^ k - 1) :
    ∃ n : ℕ, ∃ f : Fin n → Module.Dual K V, n < k ∧
      ∀ v ∈ s, ∃ i : Fin n, f i v ≠ 0 := by
  have hproper (v : V) (hv : v ∈ s) : vanishingForms (K := K) v ≠ ⊤ :=
    vanishingForms_proper (fun h => hs (h ▸ hv))
  exact cover_proper_addSubgroups_below_power s (vanishingForms (K := K)) hproper hcard

end Feit.ConductorWidth
