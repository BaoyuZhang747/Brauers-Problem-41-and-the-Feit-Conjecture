import Feit.ConjectureEWitness
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A faithful prime-order action has a primitive eigenvalue -/

noncomputable section
namespace Feit.ConductorWidth

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem semisimple_of_pow_eq_one (f : Module.End ℂ V) {n : ℕ}
    (hn : n ≠ 0) (hf : f ^ n = 1) : f.IsSemisimple := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hn) one_ne_zero).squarefree)
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, hf, sub_self]

theorem exists_nontrivial_eigenvalue_of_pow_eq_one (f : Module.End ℂ V)
    {n : ℕ} (hn : n ≠ 0) (hpow : f ^ n = 1) (hne : f ≠ 1) :
    ∃ z : ℂ, z ≠ 1 ∧ f.HasEigenvalue z := by
  classical
  by_contra h
  push_neg at h
  have heigen : ∀ z : ℂ, f.HasEigenvalue z → z = 1 := by
    intro z hz
    by_contra hz1
    exact h z hz1 hz
  have htop : f.eigenspace 1 = ⊤ := by
    apply top_unique
    rw [← (semisimple_of_pow_eq_one f hn hpow).iSup_eigenspace_eq_top]
    apply iSup_le
    intro z
    by_cases hz : f.HasEigenvalue z
    · rw [heigen z hz]
    · exact (eq_bot_iff.mpr (fun x hx => by
        have he : f.eigenspace z = ⊥ := not_not.mp hz
        simpa only [he] using hx)).le.trans bot_le
  apply hne
  apply LinearMap.ext
  intro v
  have hv : v ∈ f.eigenspace 1 := by rw [htop]; trivial
  simpa only [one_smul, Module.End.one_apply] using Module.End.mem_eigenspace_iff.mp hv

variable {G : Type*} [Group G]

/-- Faithfulness and prime order alone produce the primitive eigenline.
No eigenvalue or diagonalization datum is an input. -/
theorem primitive_eigenvalue_of_prime_order (ρ : Representation ℂ G V)
    (hfaith : Function.Injective ρ) {p : ℕ} (hp : p.Prime)
    (g : G) (hg : orderOf g = p) :
    ∃ z : ℂ, IsPrimitiveRoot z p ∧ ConjectureE.HasScalar ρ g z := by
  have hpow : (ρ g) ^ p = 1 := by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hne : ρ g ≠ 1 := by
    intro he
    have hg1 : g = 1 := hfaith (he.trans ρ.map_one.symm)
    have : p = 1 := by simpa only [hg1, orderOf_one] using hg.symm
    exact hp.ne_one this
  obtain ⟨z, hz1, hz⟩ := exists_nontrivial_eigenvalue_of_pow_eq_one (ρ g) hp.ne_zero hpow hne
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hs : ConjectureE.HasScalar ρ g z := ⟨v, hv.2, hv.apply_eq_smul⟩
  have hd : orderOf z ∣ p := hg ▸ ConjectureE.orderOf_scalar_dvd ρ hs
  have ho : orderOf z = p := ((Nat.dvd_prime hp).mp hd).resolve_left
    (fun h => hz1 (orderOf_eq_one_iff.mp h))
  exact ⟨z, IsPrimitiveRoot.iff_orderOf.mpr ho, hs⟩

end Feit.ConductorWidth
