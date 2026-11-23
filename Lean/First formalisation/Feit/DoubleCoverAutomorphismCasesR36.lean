import Feit.CenterQuotientAutomorphisms
import Feit.ComponentSourceCondition
import Mathlib.GroupTheory.Index

/-! The same centre quotient and printed outer automorphism determine the
full cover action. Only the actual quotient outer index and table fixedness
enter; no full-stabilizer or matched-pair conclusion is an input. -/
noncomputable section
namespace Feit.DoubleCoverAutomorphismCasesR36

variable {N Q : Type*} [Group N] [Group Q] [Group.IsPerfect N]

theorem automorphism_cases (p : N →* Q) (hp : Function.Surjective p)
    (hker : p.ker = Subgroup.center N)
    (hindex : (innerAutomorphisms Q).index = 2) (gamma : MulAut N)
    (houter : CenterQuotientAutomorphisms.automorphismHom p hp hker gamma ∉
      innerAutomorphisms Q) (a : MulAut N) :
    (∃ n : N, a = MulAut.conj n) ∨ (∃ n : N, a = MulAut.conj n * gamma) := by
  let D := CenterQuotientAutomorphisms.automorphismHom p hp hker
  have hconj (n : N) : D (MulAut.conj n) = MulAut.conj (p n) := by
    ext q
    obtain ⟨x, rfl⟩ := hp q
    change CenterQuotientAutomorphisms.automorphismHom p hp hker
      (MulAut.conj n) (p x) = MulAut.conj (p n) (p x)
    rw [CenterQuotientAutomorphisms.automorphismHom_projection]
    simp only [MulAut.conj_apply, map_mul, map_inv]
  have hinner (b : MulAut N) (hb : D b ∈ innerAutomorphisms Q) :
      ∃ n : N, b = MulAut.conj n := by
    obtain ⟨q, hq⟩ := hb
    obtain ⟨n, rfl⟩ := hp q
    refine ⟨n, CenterQuotientAutomorphisms.automorphismHom_injective p hp hker ?_⟩
    exact hq.symm.trans (hconj n).symm
  by_cases ha : D a ∈ innerAutomorphisms Q
  · exact Or.inl (hinner a ha)
  · have hg : (D gamma)⁻¹ ∉ innerAutomorphisms Q := by
      simpa only [Subgroup.inv_mem_iff] using houter
    have hm : D (a * gamma⁻¹) ∈ innerAutomorphisms Q := by
      rw [map_mul, map_inv]
      exact (Subgroup.mul_mem_iff_of_index_two hindex).mpr (iff_of_false ha hg)
    obtain ⟨n, hn⟩ := hinner (a * gamma⁻¹) hm
    refine Or.inr ⟨n, ?_⟩
    calc
      a = (a * gamma⁻¹) * gamma := (inv_mul_cancel_right a gamma).symm
      _ = MulAut.conj n * gamma := congrArg (fun b => b * gamma) hn

theorem stabilizer_of_moved (p : N →* Q) (hp : Function.Surjective p)
    (hker : p.ker = Subgroup.center N)
    (hindex : (innerAutomorphisms Q).index = 2) (gamma : MulAut N)
    (houter : CenterQuotientAutomorphisms.automorphismHom p hp hker gamma ∉
      innerAutomorphisms Q) (rho : OrdinaryIrreducibleCharacter N)
    (hmoved : ∃ x : N, rho.character (gamma x) ≠ rho.character x) :
    rho.automorphismStabilizer = innerAutomorphisms N := by
  apply le_antisymm _ rho.inner_le_automorphismStabilizer
  intro a ha
  rcases automorphism_cases p hp hker hindex gamma houter a with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact ⟨n, rfl⟩
  · have hi := rho.inner_le_automorphismStabilizer
      (show MulAut.conj n ∈ innerAutomorphisms N from ⟨n, rfl⟩)
    have hg : gamma ∈ rho.automorphismStabilizer := by
      simpa only [inv_mul_cancel_left] using
        rho.automorphismStabilizer.mul_mem (rho.automorphismStabilizer.inv_mem hi) ha
    obtain ⟨x, hx⟩ := hmoved
    exact False.elim (hx (hg x))

theorem stabilizer_of_fixed (p : N →* Q) (hp : Function.Surjective p)
    (hker : p.ker = Subgroup.center N)
    (hindex : (innerAutomorphisms Q).index = 2) (gamma : MulAut N)
    (houter : CenterQuotientAutomorphisms.automorphismHom p hp hker gamma ∉
      innerAutomorphisms Q) (rho : OrdinaryIrreducibleCharacter N)
    (hfixed : ∀ x : N, rho.character (gamma x) = rho.character x) :
    rho.automorphismStabilizer = ⊤ := by
  apply top_unique
  intro a _
  rcases automorphism_cases p hp hker hindex gamma houter a with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact rho.inner_le_automorphismStabilizer ⟨n, rfl⟩
  · exact rho.automorphismStabilizer.mul_mem
      (rho.inner_le_automorphismStabilizer ⟨n, rfl⟩) hfixed

end Feit.DoubleCoverAutomorphismCasesR36
