import Feit.FiniteCyclotomicFamilyTransport
import Feit.BasicSetFixedCoefficient

/-! First fixed modular constituent for actual ordinary characters realized
in one common finite cyclotomic field. Character covariance constructs all
fraction-field intertwiners used by the coefficient argument. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclotomicFamily

open SimpleRepresentationClasses

variable {G I P O k E : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]
  [Group P] [MulAction P I] {χ : I → Irr G} (R : FiniteCyclotomicFamily χ)
  [CommRing O] [IsDomain O] [Field k] [Field E] [IsAlgClosed E]
  [Algebra O R.field] [Algebra O k] [Algebra k E] [Algebra O E] [IsScalarTower O k E]

theorem exists_fixed_coefficient_of_basicSet {p ℓ : ℕ} [Fact p.Prime]
    [CharP k ℓ] [CharP E ℓ] (a : P →* MulAut G)
    (hχ : ∀ g i n, χ i ((a g).symm n) = χ (g • i) n)
    (hP : IsPGroup p P) (hℓ : ℓ.Prime)
    (system : DVRModularSystem O R.field k) (hlattice : LatticeIndependenceInput system)
    (r : CompatibleResidueRootLift O E (primeRegularExponent ℓ G))
    (htrace : StableReductionBrauerTraceInput hℓ system r)
    (S : Set (Class E G)) (hS : ∀ g c, c ∈ S → automorphism (a g) c ∈ S)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => Fin (χ i).realization.degree → R.field) R.representation r
        (selectedClass (S := S)))
    (i : I) (hi : ∀ g : P, g • i = i) :
    ∃ c : Class E G, c ∈ S ∧ (∀ g : P, automorphism (a g) c = c) ∧
      ¬ p ∣ decompositionWeightAfterExtension O k E (R.representation i) c := by
  exact BasicSetFixedCoefficient.exists_fixed_coefficient
    (fun i => Fin (χ i).realization.degree → R.field) R.representation a
    hP hℓ system hlattice r htrace
    (fun g i => R.pullEquiv (a g) i (g • i) (hχ g i)) S hS hbase i hi

end Feit.FiniteCyclotomicFamily
