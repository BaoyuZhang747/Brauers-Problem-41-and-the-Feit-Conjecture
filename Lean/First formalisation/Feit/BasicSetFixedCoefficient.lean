import Feit.ResidueBrauerBasicSet
import Feit.ActualIntegralExtensionDetector

/-! The first fixed modular constituent follows from a genuine integral
basis of character functions. The decomposition matrix is constructed and
its bijectivity is proved, rather than supplied as a premise. Published
lattice-independence and stable-reduction trace inputs remain explicit. -/

noncomputable section
namespace Feit.BasicSetFixedCoefficient

open SimpleRepresentationClasses

universe u
variable {O F k E G I P : Type u} [CommRing O] [IsDomain O]
  [Field F] [CharZero F] [Field k] [Field E] [IsAlgClosed E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Algebra O E] [IsScalarTower O k E]
  [Group G] [Finite G] [Fintype I] [DecidableEq I] [Group P] [MulAction P I]
  (V : I → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module O (V i)]
  [∀ i, Module F (V i)] [∀ i, IsScalarTower O F (V i)]
  [∀ i, FiniteDimensional F (V i)]
  (ρ : ∀ i, Representation F G (V i)) (a : P →* MulAut G)

theorem exists_fixed_coefficient {p ℓ : ℕ} [Fact p.Prime]
    [CharP k ℓ] [CharP E ℓ] (hP : IsPGroup p P) (hℓ : ℓ.Prime)
    (system : DVRModularSystem O F k) (hlattice : LatticeIndependenceInput system)
    (r : CompatibleResidueRootLift O E (primeRegularExponent ℓ G))
    (htrace : StableReductionBrauerTraceInput hℓ system r)
    (e : ∀ g i, Representation.Equiv (pull (a g) (ρ i)) (ρ (g • i)))
    (S : Set (Class E G)) (hS : ∀ g c, c ∈ S → automorphism (a g) c ∈ S)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet V ρ r (selectedClass (S := S)))
    (i : I) (hi : ∀ g : P, g • i = i) :
    ∃ c : Class E G, c ∈ S ∧ (∀ g : P, automorphism (a g) c = c) ∧
      ¬ p ∣ decompositionWeightAfterExtension O k E (ρ i) c := by
  have hbij := (ResidueBrauerBasicSet.selected_bijective_and_supported_of_basicSet
    V ρ hℓ system r htrace S hbase).1
  exact ActualIntegralExtensionDetector.exists_fixed_decomposition_coefficient
    V ρ a hP system hlattice e S hS hbij i hi

end Feit.BasicSetFixedCoefficient
