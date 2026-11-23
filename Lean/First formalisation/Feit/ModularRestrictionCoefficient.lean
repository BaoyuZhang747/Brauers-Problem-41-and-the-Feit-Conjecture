import Feit.RepresentationRestrictionScalars
import Feit.RestrictionMultiplicityGrouped
import Feit.ModularCoefficientHom

/-!
# Actual modular restriction coefficients and odd-coefficient extension

Both sides use Jordan–Hölder multiplicities of actual modules. The finite
family covers the ambient composition factors by literal module equivalences;
no coefficient identity, semisimplification, or character formula is supplied.
-/

noncomputable section
namespace Feit.ModularRestrictionCoefficient

open CompositionMultiplicity RepresentationRestrictionScalars ModularCoefficientHom
open scoped IsMulCommutative

universe u
variable {K G V M ι : Type u} [Field K] [IsAlgClosed K] [Group G] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (N : Subgroup G) [N.Normal] (ρ : Representation K N V)
  [Representation.IsIrreducible ρ] (τ : Representation K G M)
  (W : ι → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  [∀ i, FiniteDimensional K (W i)] (σ : ∀ i, Representation K G (W i))

def weight (j : ι) : ℕ :=
  multiplicity (R := MonoidAlgebra K G) (Restricted N (σ j)) (Restricted N τ)

omit [IsAlgClosed K] [FiniteDimensional K V] [N.Normal] [Representation.IsIrreducible ρ] in
theorem restriction_coefficient_formula
    (s : CompositionSeries (Submodule (MonoidAlgebra K G) (Restricted N τ)))
    (hhead : s.head = ⊥) (hlast : s.last = ⊤)
    (hcover : ∀ i : Fin s.length, ∃ j : ι,
      Nonempty (Restricted N (σ j) ≃ₗ[MonoidAlgebra K G] compositionFactor s i))
    (hdistinct : ∀ j k : ι,
      Nonempty (Restricted N (σ j) ≃ₗ[MonoidAlgebra K G] Restricted N (σ k)) → j = k) :
    coefficient N ρ τ = ∑ j : ι, weight N τ W σ j * coefficient N ρ (σ j) := by
  have h := multiplicity_restrict_grouped (S := MonoidAlgebra K N) ρ.asModule
    (fun j => Restricted N (σ j)) s hhead hlast hcover hdistinct
  rw [multiplicity_equiv ρ.asModule (restrictionEquiv N τ)] at h
  simpa only [coefficient, weight,
    multiplicity_equiv ρ.asModule (restrictionEquiv N (σ _))] using h

include σ in
theorem exists_extension_of_odd_restriction_coefficient
    [∀ i, Representation.IsIrreducible (σ i)]
    [Finite G] [IsMulCommutative (G ⧸ N)]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv ρ
      (ρ.comp (conjugationAction N g).toMonoidHom)))
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2)
    (s : CompositionSeries (Submodule (MonoidAlgebra K G) (Restricted N τ)))
    (hhead : s.head = ⊥) (hlast : s.last = ⊤)
    (hcover : ∀ i : Fin s.length, ∃ j : ι,
      Nonempty (Restricted N (σ j) ≃ₗ[MonoidAlgebra K G] compositionFactor s i))
    (hdistinct : ∀ j k : ι,
      Nonempty (Restricted N (σ j) ≃ₗ[MonoidAlgebra K G] Restricted N (σ k)) → j = k)
    (hodd : Odd (coefficient N ρ τ)) :
    ∃ π : Representation K G V, π.comp N.subtype = ρ := by
  by_contra hno
  have he : ∀ j, Even (coefficient N ρ (σ j)) := by
    intro j
    exact Nat.not_odd_iff_even.mp (fun ho => hno
      (exists_extension_of_odd_coefficient N ρ hinv (σ j) hQ hchar ho))
  choose k hk using he
  apply (Nat.not_even_iff_odd.mpr hodd)
  rw [restriction_coefficient_formula N ρ τ W σ s hhead hlast hcover hdistinct]
  refine ⟨∑ j, weight N τ W σ j * k j, ?_⟩
  simp only [hk, mul_add, Finset.sum_add_distrib]

end Feit.ModularRestrictionCoefficient
