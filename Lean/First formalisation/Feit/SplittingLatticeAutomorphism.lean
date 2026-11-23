import Feit.LatticeGroupAutomorphism
import Feit.SplittingLatticeReduction

/-! Actual decomposition coefficients after extension of the genuine residue
field are covariant under group automorphisms. The transfer uses the proved
whole coefficient-list scalar-extension formula, not a claim that individual
simple factors remain simple. In particular E may be AlgebraicClosure k,
without declaring the finite residue k algebraically closed. -/

noncomputable section
namespace Feit.StableIntegralLattice

open SimpleRepresentationClasses

universe u
variable {O F k E G V W : Type u} [CommRing O] [Field F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  {ρ : Representation F G V} {τ : Representation F G W}

omit [Finite G] in
@[simp] theorem splittingReduction_pull (L : StableIntegralLattice O ρ) (φ : MulAut G) :
    (L.pull φ).splittingReduction k E =
      SimpleRepresentationClasses.pull φ (L.splittingReduction k E) := rfl

theorem splittingCompositionWeight_pull (L : StableIntegralLattice O ρ) (φ : MulAut G)
    (c : Class E G) :
    compositionWeight ((L.pull φ).splittingReduction k E) (automorphism φ c) =
      compositionWeight (L.splittingReduction k E) c :=
  SimpleRepresentationClasses.compositionWeight_pull φ (L.splittingReduction k E) c

/-- Actual fraction-field equivalences preserve every coefficient after
residue scalar extension, by the proved exact scalar-extension formula. -/
theorem splittingReductionMultiplicity_eq_of_equiv [IsDomain O]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (M : StableIntegralLattice O τ)
    (e : Representation.Equiv ρ τ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra E G) T] :
    L.splittingReductionMultiplicity (k := k) (E := E) T =
      M.splittingReductionMultiplicity (k := k) (E := E) T := by
  apply ModularScalarExtension.multiplicity_baseChange_eq_of_classes (E := E) T
    (L.reduction k) (M.reduction k)
  intro c
  exact reductionMultiplicity_eq_of_equiv system h L M e (Carrier k G c)

theorem splittingCompositionWeight_pull_equiv [IsDomain O]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (M : StableIntegralLattice O τ)
    (φ : MulAut G) (e : Representation.Equiv (SimpleRepresentationClasses.pull φ ρ) τ)
    (c : Class E G) :
    compositionWeight (M.splittingReduction k E) (automorphism φ c) =
      compositionWeight (L.splittingReduction k E) c := by
  have he := splittingReductionMultiplicity_eq_of_equiv (E := E) system h (L.pull φ) M e
    (Carrier E G (automorphism φ c))
  exact he.symm.trans (L.splittingCompositionWeight_pull φ c)

end Feit.StableIntegralLattice

namespace Feit

open SimpleRepresentationClasses

universe u
variable {O F k E G V W : Type u} [CommRing O] [Field F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  [FiniteDimensional F V] [FiniteDimensional F W]

/-- Actual decomposition coefficient over an extension of the actual residue
field, using the proved basis-orbit lattice. -/
def decompositionWeightAfterExtension (O k E : Type u) [CommRing O] [Field k] [Field E]
    [Algebra O F] [Algebra O k] [Algebra k E] [Module O V] [IsScalarTower O F V]
    (ρ : Representation F G V) (c : Class E G) : ℕ :=
  compositionWeight ((stableIntegralLattice O ρ).splittingReduction k E) c

theorem decompositionWeightAfterExtension_eq [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (ρ : Representation F G V) (L : StableIntegralLattice O ρ) (c : Class E G) :
    decompositionWeightAfterExtension O k E ρ c =
      compositionWeight (L.splittingReduction k E) c :=
  StableIntegralLattice.splittingReductionMultiplicity_independent system h
    (stableIntegralLattice O ρ) L (Carrier E G c)

theorem decompositionWeightAfterExtension_pull_equiv [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    {ρ : Representation F G V} {τ : Representation F G W}
    (φ : MulAut G) (e : Representation.Equiv (pull φ ρ) τ) (c : Class E G) :
    decompositionWeightAfterExtension O k E τ (automorphism φ c) =
      decompositionWeightAfterExtension O k E ρ c :=
  StableIntegralLattice.splittingCompositionWeight_pull_equiv system h
    (stableIntegralLattice O ρ) (stableIntegralLattice O τ) φ e c

end Feit
