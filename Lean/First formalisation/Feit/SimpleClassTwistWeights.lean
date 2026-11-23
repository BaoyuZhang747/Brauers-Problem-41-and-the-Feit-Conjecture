import Feit.CompositionMultiplicityTwist
import Feit.SimpleClassTwists
import Feit.SimpleClassRestrictionFormula

/-! Simultaneous scalar twisting preserves the actual composition weights on
the constructed finite simple classes. This is deduced from genuine
group-algebra semilinear transport and the proved class equivalence witnesses. -/

noncomputable section
namespace Feit.CompositionMultiplicity

universe u
variable {R T U M : Type u} [Ring R]
  [AddCommGroup T] [Module R T] [AddCommGroup U] [Module R U]
  [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]

theorem multiplicity_target_equiv (e : T ≃ₗ[R] U) :
    multiplicity (R := R) T M = multiplicity (R := R) U M := by
  classical
  unfold multiplicity seriesMultiplicity
  apply Finset.sum_congr rfl
  intro i _
  have h : Nonempty (T ≃ₗ[R] compositionFactor (chosenSeries (R := R) M) i) ↔
      Nonempty (U ≃ₗ[R] compositionFactor (chosenSeries (R := R) M) i) :=
    ⟨fun ⟨a⟩ => ⟨e.symm.trans a⟩, fun ⟨a⟩ => ⟨e.trans a⟩⟩
  simp only [indicator, h]

end Feit.CompositionMultiplicity

namespace Feit.SimpleRepresentationClasses

open Representation WreathTensor CompositionMultiplicity

universe u
variable {K G M : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

local instance (τ : Representation K G M) : IsNoetherian (MonoidAlgebra K G) τ.asModule :=
  isNoetherian_of_tower K (τ.asModuleEquiv.isNoetherian_iff.mpr inferInstance)
local instance (τ : Representation K G M) : IsArtinian (MonoidAlgebra K G) τ.asModule :=
  isArtinian_of_tower K (τ.asModuleEquiv.isArtinian_iff.mpr inferInstance)

theorem compositionWeight_eq_repMultiplicity (τ : Representation K G M) (c : Class K G) :
    compositionWeight τ c =
      multiplicity (R := MonoidAlgebra K G) (representation K G c).asModule τ.asModule :=
  multiplicity_target_equiv (GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)).symm

/-- The actual class permutation and actual ambient twist preserve the coefficient. -/
theorem compositionWeight_twist (ℓ : G →* Kˣ) (τ : Representation K G M) (c : Class K G) :
    compositionWeight (scalarTwist ℓ τ) (twist ℓ c) = compositionWeight τ c := by
  rw [compositionWeight_eq_repMultiplicity, compositionWeight_eq_repMultiplicity]
  rw [multiplicity_target_equiv (moduleEquivOfEquiv (twistEquiv ℓ c))]
  exact CompositionMultiplicityTwist.multiplicity_unitTwist ℓ (representation K G c) τ

/-- Equality of the actual reduced formal factor sums gives invariance of their
weights under the constructed class action. -/
theorem compositionWeight_invariant_of_twist_coefficients
    (ℓ : G →* Kˣ) (τ : Representation K G M)
    (h : ∀ c : Class K G, compositionWeight (scalarTwist ℓ τ) c = compositionWeight τ c)
    (c : Class K G) : compositionWeight τ (twist ℓ c) = compositionWeight τ c :=
  (h (twist ℓ c)).symm.trans (compositionWeight_twist ℓ τ c)

end Feit.SimpleRepresentationClasses
