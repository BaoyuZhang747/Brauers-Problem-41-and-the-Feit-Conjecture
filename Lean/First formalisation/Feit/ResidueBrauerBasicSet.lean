import Feit.StableReductionBrauerTrace
import Feit.ResidueBrauerIndependence
import Feit.IntegralFunctionBasis
import Feit.IntegralDecompositionExtensionCovariance
import Feit.SelectedSimpleClassAction

/-! The source definition of an integral basic set uses genuine character
functions. Here it implies bijectivity of the literal splitting-reduction
matrix, and also implies that every coefficient outside the selected classes
is zero. Neither matrix conclusion is part of the basic-set hypothesis. -/

noncomputable section
namespace Feit.ResidueBrauerBasicSet

open SimpleRepresentationClasses
open IntegralDecompositionExtensionCovariance

universe u
variable {p : ℕ} {O F k E G I C : Type u}
  [CommRing O] [IsDomain O] [Field F] [CharZero F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Algebra O E] [IsScalarTower O k E]
  [CharP k p] [CharP E p] [IsAlgClosed E] [Group G] [Finite G]
  [Fintype I] [Fintype C]
  (V : I → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module O (V i)]
  [∀ i, Module F (V i)] [∀ i, IsScalarTower O F (V i)]
  [∀ i, FiniteDimensional F (V i)] (ρ : ∀ i, Representation F G (V i))

/-- Literal regular restrictions form a Z-basis of the lattice spanned by
the specified genuine irreducible Brauer functions. -/
def IsIntegralBasicSet
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (classes : C → Class E G) : Prop :=
  IntegralFunctionBasis.IsBasisOfLattice
    (fun i (g : PrimeRegularElement (G := G) p) => (ρ i).character g.val)
    (fun c => ResidueBrauerCharacter.character (K := F) r (representation E G (classes c)))

omit [Fintype I] in
theorem ordinaryRestriction_eq_sum_weights
    (hp : p.Prime) (system : DVRModularSystem O F k)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (h : StableReductionBrauerTraceInput hp system r) (i : I) :
    (fun g : PrimeRegularElement (G := G) p => (ρ i).character g.val) =
      ∑ c : Class E G, coefficientMatrix V ρ O k E i c •
        ResidueBrauerCharacter.character (K := F) r (representation E G c) := by
  simpa only [coefficientMatrix, decompositionWeightAfterExtension, compositionWeight,
    Nat.cast_smul_eq_nsmul] using
    StableIntegralLattice.ordinaryRestriction_eq_sum_reductionCoefficients hp system r h
      (stableIntegralLattice O (ρ i))

/-- The actual integral decomposition isomorphism and its support are
consequences of the function-basis definition and proved independence. -/
theorem bijective_and_supported_of_basicSet
    (hp : p.Prime) (system : DVRModularSystem O F k)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (h : StableReductionBrauerTraceInput hp system r)
    (classes : C → Class E G) (hinj : Function.Injective classes)
    (hbase : IsIntegralBasicSet V ρ r classes) :
    Function.Bijective (selectedDecompositionMap (O := O) (k := k) V ρ classes) ∧
      ∀ i c, c ∉ Set.range classes → decompositionWeightAfterExtension O k E (ρ i) c = 0 := by
  let := system.fractionField
  have hb := (ResidueBrauerCharacter.simpleCharacters_linearIndependent hp r
    (IsFractionRing.injective O F)).restrict_scalars' ℤ
  obtain ⟨hbij, hsupp⟩ := IntegralFunctionBasis.bijective_and_supported
    (fun i (g : PrimeRegularElement (G := G) p) => (ρ i).character g.val)
    (fun c => ResidueBrauerCharacter.character (K := F) r (representation E G c))
    (coefficientMatrix V ρ O k E) classes hinj hb
    (ordinaryRestriction_eq_sum_weights V ρ hp system r h) hbase
  refine ⟨hbij, ?_⟩
  intro i c hc
  have hz := hsupp i c hc
  change (decompositionWeightAfterExtension O k E (ρ i) c : ℤ) = 0 at hz
  exact_mod_cast hz

/-- Specialization to the literal subset of absolute simple classes. -/
theorem selected_bijective_and_supported_of_basicSet
    (hp : p.Prime) (system : DVRModularSystem O F k)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (h : StableReductionBrauerTraceInput hp system r) (S : Set (Class E G))
    (hbase : IsIntegralBasicSet V ρ r (selectedClass (S := S))) :
    Function.Bijective
      (selectedDecompositionMap (O := O) (k := k) V ρ (selectedClass (S := S))) ∧
      ∀ i c, c ∉ S → decompositionWeightAfterExtension O k E (ρ i) c = 0 := by
  obtain ⟨hbij, hsupp⟩ := bijective_and_supported_of_basicSet V ρ hp system r h
    (selectedClass (S := S)) (selectedClass_injective S) hbase
  refine ⟨hbij, fun i c hc => hsupp i c ?_⟩
  rintro ⟨j, rfl⟩
  exact hc j.down.property

end Feit.ResidueBrauerBasicSet
