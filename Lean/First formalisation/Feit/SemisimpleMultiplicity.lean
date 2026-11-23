import Feit.CompositionMultiplicityExact
import Mathlib.LinearAlgebra.Pi

/-! Actual composition counts for copies of a simple module, and detection
of occurrences by genuine nonzero homomorphisms in a semisimple module. -/

noncomputable section
namespace Feit.CompositionMultiplicity

universe u
variable {R : Type u} [Ring R]
  (T M : Type u) [AddCommGroup T] [Module R T]
  [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]

open scoped IsSimpleOrder in
theorem multiplicity_simple [IsSimpleModule R M] :
    multiplicity (R := R) T M = indicator (R := R) T M := by
  let s : CompositionSeries (Submodule R M) :=
    (RelSeries.singleton _ ⊥).snoc ⊤ bot_covBy_top
  rw [multiplicity_eq_series T M s (RelSeries.head_snoc _ _ _)
    (RelSeries.last_snoc _ _ _)]
  change (∑ i : Fin 1, indicator (R := R) T (compositionFactor s i)) = _
  rw [Fin.sum_univ_one]
  have he : compositionFactor s ⟨0, by change 0 < 1; decide⟩ ≃ₗ[R] M := by
    change ((⊤ : Submodule R M) ⧸ (⊥ : Submodule R M).comap
      (⊤ : Submodule R M).subtype) ≃ₗ[R] M
    exact (Submodule.quotEquivOfEqBot _ (by simp)).trans Submodule.topEquiv
  exact indicator_equiv T he

theorem multiplicity_self [IsSimpleModule R T] : multiplicity (R := R) T T = 1 := by
  rw [multiplicity_simple]
  simp [indicator, show Nonempty (T ≃ₗ[R] T) from ⟨LinearEquiv.refl R T⟩]

theorem multiplicity_prod {X : Type u} [AddCommGroup X] [Module R X]
    [IsNoetherian R X] [IsArtinian R X] :
    multiplicity (R := R) T (M × X) =
      multiplicity (R := R) T M + multiplicity (R := R) T X := by
  apply multiplicity_exact T (LinearMap.inl R M X) (LinearMap.snd R M X)
  · exact fun x y h => congrArg Prod.fst h
  · exact fun x => ⟨(0, x), rfl⟩
  · intro x
    change x.2 = 0 ↔ ∃ y, (y, 0) = x
    exact ⟨fun h => ⟨x.1, by cases x; simp_all⟩, fun ⟨y, h⟩ => by cases h; rfl⟩

theorem multiplicity_copies [IsSimpleModule R T] (n : ℕ) :
    multiplicity (R := R) T (Fin n → T) = n := by
  induction n with
  | zero => exact multiplicity_subsingleton T
  | succ n ih =>
    rw [multiplicity_equiv T (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => T)).symm,
      multiplicity_prod, multiplicity_self, ih]
    omega

variable {M}

/-- A simple factor of a semisimple module is represented by an actual
injection into that module, constructed through a complement. -/
theorem nonzeroHom_of_positive_multiplicity [IsSimpleModule R T]
    [IsSemisimpleModule R M] (h : 0 < multiplicity (R := R) T M) :
    ∃ f : T →ₗ[R] M, f ≠ 0 := by
  classical
  let s := chosenSeries (R := R) M
  have hex : ∃ i : Fin s.length, Nonempty (T ≃ₗ[R] compositionFactor s i) := by
    by_contra hn
    have hz : multiplicity (R := R) T M = 0 := by
      unfold multiplicity seriesMultiplicity
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun hi => hn ⟨i, hi⟩)
    omega
  obtain ⟨i, ⟨e⟩⟩ := hex
  let J : Submodule R (s i.succ) := (s i.castSucc).comap (s i.succ).subtype
  obtain ⟨L, ⟨q⟩⟩ := IsSemisimpleModule.exists_submodule_linearEquiv_quotient J
  let f : T →ₗ[R] M := (s i.succ).subtype.comp (L.subtype.comp
    (q.symm.toLinearMap.comp e.toLinearMap))
  have hf : Function.Injective f :=
    (s i.succ).injective_subtype.comp (L.injective_subtype.comp
      (q.symm.injective.comp e.injective))
  refine ⟨f, ?_⟩
  intro hz
  let : Nontrivial T := IsSimpleModule.nontrivial R T
  obtain ⟨x, hx⟩ := exists_ne (0 : T)
  apply hx
  apply hf
  simp [hz]

end Feit.CompositionMultiplicity
