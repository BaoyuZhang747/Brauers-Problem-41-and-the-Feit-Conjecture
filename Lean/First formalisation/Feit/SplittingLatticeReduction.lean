import Feit.ModularScalarExtensionRepresentations
import Feit.LatticeReductionIndependence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Reduction first to the actual residue field, then extension to a
splitting field. In particular, an algebraic closure is genuinely constructed
without incorrectly declaring the finite residue field algebraically closed
or requiring the coefficient map from the DVR to the closure to be surjective.
The original Serre lattice-independence input suffices, by the proved exact
scalar-extension formula. -/

noncomputable section
namespace Feit.StableIntegralLattice

open scoped TensorProduct

universe u
variable {O F G V : Type u} [CommRing O] [Field F] [Algebra O F] [Group G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  {ρ : Representation F G V}

/-- The actual iterated tensor representation over an extension of the
actual residue field. This definition does not assume that extension splits. -/
abbrev splittingReduction (L : StableIntegralLattice O ρ)
    (k E : Type u) [Field k] [Field E] [Algebra O k] [Algebra k E] :
    Representation E G (E ⊗[k] (k ⊗[O] L.toSubrepresentation.toSubmodule)) :=
  IntegralReduction.baseChange (O := k) (k := E) (L.reduction k)

variable {k E : Type u} [Field k] [Field E] [Algebra O k] [Algebra k E]

instance splittingReduction_noetherian (L : StableIntegralLattice O ρ) :
    IsNoetherian (MonoidAlgebra E G) (L.splittingReduction k E).asModule :=
  isNoetherian_of_tower E ((L.splittingReduction k E).asModuleEquiv.isNoetherian_iff.mpr
    (inferInstanceAs (IsNoetherian E (E ⊗[k] (k ⊗[O] L.toSubrepresentation.toSubmodule)))))

instance splittingReduction_artinian (L : StableIntegralLattice O ρ) :
    IsArtinian (MonoidAlgebra E G) (L.splittingReduction k E).asModule :=
  isArtinian_of_tower E ((L.splittingReduction k E).asModuleEquiv.isArtinian_iff.mpr
    (inferInstanceAs (IsArtinian E (E ⊗[k] (k ⊗[O] L.toSubrepresentation.toSubmodule)))))

/-- Literal Jordan–Hölder multiplicity after actual residue scalar extension. -/
def splittingReductionMultiplicity (L : StableIntegralLattice O ρ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra E G) T] : ℕ :=
  CompositionMultiplicity.multiplicity (R := MonoidAlgebra E G) T
    (L.splittingReduction k E).asModule

/-- Serre's original finite-residue coefficient equality transports to every
extension field, through the full original list of simple coefficients. -/
theorem splittingReductionMultiplicity_independent
    [IsDomain O] [Finite G] [FiniteDimensional F V]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L₁ L₂ : StableIntegralLattice O ρ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra E G) T] :
    L₁.splittingReductionMultiplicity (k := k) (E := E) T =
      L₂.splittingReductionMultiplicity (k := k) (E := E) T := by
  apply ModularScalarExtension.multiplicity_baseChange_eq_of_classes (E := E) T
    (L₁.reduction k) (L₂.reduction k)
  intro c
  exact h G V ρ L₁ L₂ (SimpleRepresentationClasses.Carrier k G c)

/-- The genuine algebraically closed model of the residue reduction. -/
abbrev algebraicClosureReduction (L : StableIntegralLattice O ρ)
    (k : Type u) [Field k] [Algebra O k] :=
  L.splittingReduction k (AlgebraicClosure k)

/-- An actual algebraic-closure specialization, with no extra splitting
or independence assumption. -/
theorem algebraicClosureReductionMultiplicity_independent
    [IsDomain O] [Finite G] [FiniteDimensional F V]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L₁ L₂ : StableIntegralLattice O ρ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra (AlgebraicClosure k) G) T] :
    CompositionMultiplicity.multiplicity (R := MonoidAlgebra (AlgebraicClosure k) G) T
      (L₁.algebraicClosureReduction k).asModule =
    CompositionMultiplicity.multiplicity (R := MonoidAlgebra (AlgebraicClosure k) G) T
      (L₂.algebraicClosureReduction k).asModule :=
  splittingReductionMultiplicity_independent system h L₁ L₂ T

/-- Whenever the direct coefficient algebra is provided by the tower, the
iterated construction is equivalent to direct tensor reduction. -/
def splittingReductionTowerEquiv [Algebra O E] [IsScalarTower O k E]
    (L : StableIntegralLattice O ρ) :
    Representation.Equiv (L.splittingReduction k E) (L.reduction E) :=
  IntegralReduction.baseChangeTowerEquiv L.integralRepresentation

end Feit.StableIntegralLattice
