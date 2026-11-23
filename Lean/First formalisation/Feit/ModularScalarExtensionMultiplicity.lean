import Feit.ModularScalarExtensionExact
import Feit.RestrictionMultiplicity
import Mathlib.Algebra.BigOperators.Fin

/-! Extension of the complete composition-factor sum. Simple modules over
the original field may split over the larger field. The formula includes
their actual extended multiplicities, so no splitting-field hypothesis is
silently inserted. -/

noncomputable section
namespace Feit.ModularScalarExtension

open CompositionMultiplicity

universe u
variable {k E G : Type u} [Field k] [Field E] [Algebra k E] [Group G]
  (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra E G) T]
  (M : Type u) [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M] [FiniteDimensional k M]

def coefficient : ℕ :=
  multiplicity (R := MonoidAlgebra E G) T (Extended (k := k) (G := G) (M := M) E)

variable {M}

theorem coefficient_equiv {N : Type u} [AddCommGroup N] [Module k N]
    [Module (MonoidAlgebra k G) N] [IsScalarTower k (MonoidAlgebra k G) N]
    [FiniteDimensional k N] (e : M ≃ₗ[MonoidAlgebra k G] N) :
    coefficient (k := k) (E := E) (G := G) T M = coefficient (k := k) (E := E) (G := G) T N :=
  multiplicity_equiv T (equiv (E := E) e)

theorem coefficient_exact {N P : Type u} [AddCommGroup N] [Module k N]
    [Module (MonoidAlgebra k G) N] [IsScalarTower k (MonoidAlgebra k G) N]
    [FiniteDimensional k N] [AddCommGroup P] [Module k P]
    [Module (MonoidAlgebra k G) P] [IsScalarTower k (MonoidAlgebra k G) P]
    [FiniteDimensional k P]
    (f : N →ₗ[MonoidAlgebra k G] M) (g : M →ₗ[MonoidAlgebra k G] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g) :
    coefficient (k := k) (E := E) (G := G) T M = coefficient (k := k) (E := E) (G := G) T N + coefficient (k := k) (E := E) (G := G) T P :=
  multiplicity_exact T (map (E := E) f) (map (E := E) g)
    (map_injective f hf) (map_surjective g hg) (map_exact f g h)

theorem coefficient_subsingleton [Subsingleton M] : coefficient (k := k) (E := E) (G := G) T M = 0 := by
  let : Subsingleton (Extended (k := k) (G := G) (M := M) E) :=
    (extendedRepresentation (E := E) (k := k) (G := G) (M := M)).asModuleEquiv.injective.subsingleton
  exact multiplicity_subsingleton T

private theorem sum_of_steps (n : ℕ) (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ)
    (h : ∀ i, a i.succ = a i.castSucc + b i) :
    a (Fin.last n) = a 0 + ∑ i, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    change a (Fin.last n).succ = _
    rw [h (Fin.last n), Fin.sum_univ_castSucc]
    have hi := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      (fun i => h i.castSucc)
    simpa only [Fin.castSucc_zero, add_assoc] using congrArg (· + b (Fin.last n)) hi

theorem coefficient_step (s : CompositionSeries (Submodule (MonoidAlgebra k G) M))
    (i : Fin s.length) :
    coefficient (k := k) (E := E) (G := G) T (s i.succ) = coefficient (k := k) (E := E) (G := G) T (s i.castSucc) +
      coefficient (k := k) (E := E) (G := G) T (compositionFactor s i) := by
  let f := Submodule.inclusion (s.step i).le
  let J := (s i.castSucc).comap (s i.succ).subtype
  exact coefficient_exact T f J.mkQ
    (Submodule.inclusion_injective (s.step i).le) J.mkQ_surjective
    (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_inclusion]))

theorem coefficient_eq_sum (s : CompositionSeries (Submodule (MonoidAlgebra k G) M))
    (hhead : s.head = ⊥) (hlast : s.last = ⊤) :
    coefficient (k := k) (E := E) (G := G) T M =
      ∑ i : Fin s.length, coefficient (k := k) (E := E) (G := G) T (compositionFactor s i) := by
  have h := sum_of_steps s.length (fun i => coefficient (k := k) (E := E) (G := G) T (s i))
    (fun i => coefficient (k := k) (E := E) (G := G) T (compositionFactor s i)) (coefficient_step T s)
  change coefficient (k := k) (E := E) (G := G) T s.last = coefficient (k := k) (E := E) (G := G) T s.head + _ at h
  rw [hhead, hlast, coefficient_subsingleton (k := k) (E := E) (G := G) T
    (M := (⊥ : Submodule (MonoidAlgebra k G) M)), zero_add] at h
  exact (coefficient_equiv T (Submodule.topEquiv (R := MonoidAlgebra k G) (M := M))).symm.trans h

local instance : IsNoetherian (MonoidAlgebra k G) M := isNoetherian_of_tower k inferInstance
local instance : IsArtinian (MonoidAlgebra k G) M := isArtinian_of_tower k inferInstance

theorem coefficient_grouped {ι : Type u} [Fintype ι]
    (X : ι → Type u) [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    [∀ i, Module (MonoidAlgebra k G) (X i)]
    [∀ i, IsScalarTower k (MonoidAlgebra k G) (X i)] [∀ i, FiniteDimensional k (X i)]
    (s : CompositionSeries (Submodule (MonoidAlgebra k G) M))
    (hhead : s.head = ⊥) (hlast : s.last = ⊤)
    (hcover : ∀ i : Fin s.length, ∃ j : ι, Nonempty (X j ≃ₗ[MonoidAlgebra k G] compositionFactor s i))
    (hdistinct : ∀ j l : ι, Nonempty (X j ≃ₗ[MonoidAlgebra k G] X l) → j = l) :
    coefficient (k := k) (E := E) (G := G) T M = ∑ j : ι,
      multiplicity (R := MonoidAlgebra k G) (X j) M * coefficient (k := k) (E := E) (G := G) T (X j) := by
  classical
  rw [coefficient_eq_sum T s hhead hlast]
  simp_rw [multiplicity_eq_series (R := MonoidAlgebra k G) _ M s hhead hlast,
    seriesMultiplicity, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨j, ⟨e⟩⟩ := hcover i
  have hj : ∀ l : ι, Nonempty (X l ≃ₗ[MonoidAlgebra k G] compositionFactor s i) ↔ l = j := by
    intro l
    exact ⟨fun ⟨f⟩ => hdistinct l j ⟨f.trans e.symm⟩, fun h => h ▸ ⟨e⟩⟩
  simp only [indicator, hj, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
  exact (coefficient_equiv T e).symm

end Feit.ModularScalarExtension

