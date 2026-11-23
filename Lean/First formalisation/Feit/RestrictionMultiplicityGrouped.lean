import Feit.RestrictionMultiplicity

/-! Grouping the actual restriction coefficient identity by pairwise
nonisomorphic ambient factor representatives. Coverage is by actual module
equivalences; neither the coefficient identity nor any character identity is
an input. -/

noncomputable section
namespace Feit.CompositionMultiplicity

universe u
variable {R S M : Type u} [Ring R] [Ring S] [SMul S R]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [IsNoetherian S M] [IsArtinian S M] [IsNoetherian R M] [IsArtinian R M]
  {ι : Type u} [Fintype ι]
  (T : Type u) [AddCommGroup T] [Module S T]
  (X : ι → Type u) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  [∀ i, Module S (X i)] [∀ i, IsScalarTower S R (X i)]
  [∀ i, IsNoetherian S (X i)] [∀ i, IsArtinian S (X i)]

theorem multiplicity_restrict_grouped
    (s : CompositionSeries (Submodule R M)) (hhead : s.head = ⊥) (hlast : s.last = ⊤)
    (hcover : ∀ i : Fin s.length, ∃ j : ι, Nonempty (X j ≃ₗ[R] compositionFactor s i))
    (hdistinct : ∀ j k : ι, Nonempty (X j ≃ₗ[R] X k) → j = k) :
    multiplicity (R := S) T M =
      ∑ j : ι, multiplicity (R := R) (X j) M * multiplicity (R := S) T (X j) := by
  classical
  rw [multiplicity_restrict_eq_sum T s hhead hlast]
  simp_rw [multiplicity_eq_series (R := R) _ M s hhead hlast,
    seriesMultiplicity, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨j, ⟨e⟩⟩ := hcover i
  have hj : ∀ k : ι, Nonempty (X k ≃ₗ[R] compositionFactor s i) ↔ k = j := by
    intro k
    exact ⟨fun ⟨f⟩ => hdistinct k j ⟨f.trans e.symm⟩,
      fun h => h ▸ ⟨e⟩⟩
  simp only [indicator, hj, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
  exact (multiplicity_equiv T (e.restrictScalars S)).symm

end Feit.CompositionMultiplicity
