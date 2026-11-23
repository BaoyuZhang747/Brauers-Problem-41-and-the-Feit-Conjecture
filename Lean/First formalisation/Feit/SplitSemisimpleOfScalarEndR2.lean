import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! A genuine split Wedderburn decomposition from scalar endomorphisms.
Mathlib first decomposes the actual algebra using actual simple left ideals
and their opposite endomorphism algebras. Surjectivity of the scalar map on
those endomorphisms identifies each precise coefficient algebra with the
base field. No matrix decomposition is assumed.

The second theorem permits a complete family of actual modules instead of
the selected simple ideals. This is an algebraic auxiliary: scalar
endomorphisms are not asserted to follow from a literature input here.
-/

noncomputable section
namespace Feit.SplitSemisimpleOfScalarEndR2

variable (k A : Type*) [Field k] [Ring A] [Algebra k A] [IsSemisimpleRing A]

theorem exists_matrix_product_of_scalar_end
    (hscalar : ∀ (I : Ideal A), IsSimpleModule A I →
      Function.Surjective (algebraMap k (Module.End A I))) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) := by
  classical
  obtain ⟨n, S, d, hS, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_end_mulOpposite k A
  let scalarEquiv (i : Fin n) : k ≃ₐ[k] Module.End A (S i) := by
    let : IsSimpleModule A (S i) := hS i
    let : Nontrivial (S i) := IsSimpleModule.nontrivial A (S i)
    exact AlgEquiv.ofBijective (Algebra.ofId k (Module.End A (S i)))
      ⟨(algebraMap k (Module.End A (S i))).injective, hscalar (S i) (hS i)⟩
  refine ⟨n, d, hd, ⟨e.trans (AlgEquiv.piCongrRight fun i => ?_)⟩⟩
  exact AlgEquiv.mapMatrix
    ((AlgEquiv.op (scalarEquiv i).symm).trans (AlgEquiv.toOpposite k k).symm)

section CompleteFamily
variable {ι : Type*} (V : ι → Type*)
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module A (V i)]
  [∀ i, IsScalarTower k A (V i)]

theorem exists_matrix_product_of_complete_family
    (hcomplete : ∀ (I : Ideal A), IsSimpleModule A I → ∃ i, Nonempty (I ≃ₗ[A] V i))
    (hscalar : ∀ i, Function.Surjective (algebraMap k (Module.End A (V i)))) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) := by
  apply exists_matrix_product_of_scalar_end k A
  intro I hI f
  obtain ⟨i, ⟨e⟩⟩ := hcomplete I hI
  obtain ⟨c, hc⟩ := hscalar i (e.conjAlgEquiv k f)
  refine ⟨c, (e.conjAlgEquiv k).injective ?_⟩
  rw [AlgEquiv.commutes]
  exact hc

end CompleteFamily
end Feit.SplitSemisimpleOfScalarEndR2
