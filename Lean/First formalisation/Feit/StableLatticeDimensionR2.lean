import Feit.StableIntegralLatticeScalarExtension
import Feit.SplittingLatticeReduction
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Localization

/-! Actual dimension preservation for a stable lattice over a principal
ideal domain, first in its fraction field and then after residue extension. -/

noncomputable section
namespace Feit.StableIntegralLattice
open scoped TensorProduct

universe u
variable {O F k E G V : Type u} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [Field F] [Field k] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra O k] [Algebra k E] [Group G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  {ρ : Representation F G V} (L : StableIntegralLattice O ρ)

/-- A finite torsion-free lattice is free, and scalar extension preserves
its rank over either the fraction field or a residue extension. -/
theorem splittingReduction_finrank :
    Module.finrank E (E ⊗[k] (k ⊗[O] L.toSubrepresentation.toSubmodule)) =
      Module.finrank F V := by
  let : Module.IsTorsionFree O F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective O F)
  let : Module.IsTorsionFree O V := Module.IsTorsionFree.trans F
  let : Module.Free O L.toSubrepresentation.toSubmodule :=
    Module.free_of_finite_type_torsion_free'
  let : Module.Flat O F := IsLocalization.flat F (nonZeroDivisors O)
  rw [Module.finrank_baseChange, Module.finrank_baseChange]
  have h := L.scalarExtensionLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange] at h
  exact h

end Feit.StableIntegralLattice
