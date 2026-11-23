import Feit.GroupAlgebraRepresentation
import Feit.ModularCoefficientHom
import Feit.RestrictionMultiplicity

/-!
# An odd actual restriction coefficient forces extension

The ambient module may be nonsimple and nonsemisimple. Its actual composition
series is chosen, each actual quotient carries its constructed simple group
representation, and the proved restriction coefficient identity supplies the
parity argument. There is no representative-family coverage, projective
extension, multiplicity formula, or coboundary premise.
-/

noncomputable section
namespace Feit.ModularOddCoefficientExtension

open CompositionMultiplicity RepresentationRestrictionScalars ModularCoefficientHom
open scoped IsMulCommutative

universe u
variable {K G V M : Type u} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (N : Subgroup G) [N.Normal] (ρ : Representation K N V)
  [Representation.IsIrreducible ρ] (τ : Representation K G M)

instance : FiniteDimensional K (Restricted N τ) :=
  inferInstanceAs (FiniteDimensional K τ.asModule)

instance : IsScalarTower K (MonoidAlgebra K G) (Restricted N τ) :=
  inferInstanceAs (IsScalarTower K (MonoidAlgebra K G) τ.asModule)

/-- The module-theoretic odd-coefficient detector. -/
theorem exists_extension
    [Finite G] [IsMulCommutative (G ⧸ N)]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv ρ
      (ρ.comp (conjugationAction N g).toMonoidHom)))
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2)
    (hodd : Odd (coefficient N ρ τ)) :
    ∃ π : Representation K G V, π.comp N.subtype = ρ := by
  classical
  by_contra hno
  let s := chosenSeries (R := MonoidAlgebra K G) (Restricted N τ)
  have hsum := multiplicity_restrict_eq_sum (S := MonoidAlgebra K N) ρ.asModule s
    (chosenSeries_head _) (chosenSeries_last _)
  rw [multiplicity_equiv ρ.asModule (restrictionEquiv N τ)] at hsum
  have he : ∀ i : Fin s.length,
      Even (multiplicity (R := MonoidAlgebra K N) ρ.asModule (compositionFactor s i)) := by
    intro i
    let F := compositionFactor s i
    let : IsSimpleModule (MonoidAlgebra K G) F := compositionFactor_isSimple s i
    let σ := GroupAlgebraRepresentation.representation (K := K) (G := G) (M := F)
    have hc : Even (coefficient N ρ σ) := Nat.not_odd_iff_even.mp (fun ho => hno
      (exists_extension_of_odd_coefficient N ρ hinv σ hQ hchar ho))
    have heq := multiplicity_equiv ρ.asModule
      (GroupAlgebraRepresentation.normalEquiv (K := K) (M := F) N)
    exact heq ▸ hc
  choose k hk using he
  apply (Nat.not_even_iff_odd.mpr hodd)
  change Even (multiplicity (R := MonoidAlgebra K N) ρ.asModule
    (Representation.asModule (τ.comp N.subtype)))
  rw [hsum]
  exact ⟨∑ i, k i, by simp only [hk, Finset.sum_add_distrib]⟩

end Feit.ModularOddCoefficientExtension
