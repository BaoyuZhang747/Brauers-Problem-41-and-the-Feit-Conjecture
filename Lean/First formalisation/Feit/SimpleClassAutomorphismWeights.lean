import Feit.SimpleClassAutomorphismMultiplicity
import Feit.SimpleClassTwistWeights

/-! Actual composition weights on all simple classes are equivariant under
group automorphisms. An equivalence of the ambient representation supplies
weight invariance; no coefficient invariance is assumed. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation CompositionMultiplicity

universe u
variable {K G M W : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

local instance (τ : Representation K G M) : IsNoetherian (MonoidAlgebra K G) τ.asModule :=
  isNoetherian_of_tower K inferInstance
local instance (τ : Representation K G M) : IsArtinian (MonoidAlgebra K G) τ.asModule :=
  isArtinian_of_tower K inferInstance
local instance (τ : Representation K G W) : IsNoetherian (MonoidAlgebra K G) τ.asModule :=
  isNoetherian_of_tower K inferInstance
local instance (τ : Representation K G W) : IsArtinian (MonoidAlgebra K G) τ.asModule :=
  isArtinian_of_tower K inferInstance

theorem compositionWeight_equiv {τ : Representation K G M} {υ : Representation K G W}
    (e : Equiv τ υ) (c : Class K G) : compositionWeight τ c = compositionWeight υ c := by
  rw [compositionWeight_eq_repMultiplicity, compositionWeight_eq_repMultiplicity]
  exact multiplicity_equiv _ (moduleEquivOfEquiv e)

theorem compositionWeight_pull (φ : MulAut G) (τ : Representation K G M) (c : Class K G) :
    compositionWeight (pull φ τ) (automorphism φ c) = compositionWeight τ c := by
  rw [compositionWeight_eq_repMultiplicity, compositionWeight_eq_repMultiplicity]
  rw [multiplicity_target_equiv (moduleEquivOfEquiv (automorphismEquiv φ c))]
  exact (multiplicity_pull φ (representation K G c) τ).symm

theorem compositionWeight_invariant_of_pull_equiv
    (φ : MulAut G) (τ : Representation K G M) (e : Equiv (pull φ τ) τ)
    (c : Class K G) : compositionWeight τ (φ • c) = compositionWeight τ c :=
  (compositionWeight_equiv e (φ • c)).symm.trans (compositionWeight_pull φ τ c)

end Feit.SimpleRepresentationClasses
