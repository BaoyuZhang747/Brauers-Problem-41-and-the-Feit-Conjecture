import Feit.OrdinaryFamilyFixedCoefficient
import Feit.OrdinaryCharacterAction

/-! Literal ordinary and modular basic-set carriers give the first fixed
coefficient. Neither the finite ordinary index nor its group action is
supplied: both are built from the actual stable set of characters. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SelectedOrdinaryFixedCoefficient

open SimpleRepresentationClasses OrdinaryCharacterAction

variable {G P O k E : Type} [Group G] [Finite G] [Group P]
  (B : Set (Irr G))
  (R : FiniteCyclotomicFamily (selectedCharacter (B := B)))
  [CommRing O] [IsDomain O] [Field k] [Field E] [IsAlgClosed E]
  [Algebra O R.field] [Algebra O k] [Algebra k E] [Algebra O E] [IsScalarTower O k E]

theorem exists_fixed_coefficient {p ℓ : ℕ} [Fact p.Prime]
    [CharP k ℓ] [CharP E ℓ] (a : P →* MulAut G)
    (hB : IsStable a B) (hP : IsPGroup p P) (hℓ : ℓ.Prime)
    (system : DVRModularSystem O R.field k) (hlattice : LatticeIndependenceInput system)
    (r : CompatibleResidueRootLift O E (primeRegularExponent ℓ G))
    (htrace : StableReductionBrauerTraceInput hℓ system r)
    (S : Set (Class E G)) (hS : ∀ g c, c ∈ S → automorphism (a g) c ∈ S)
    (hbase : ResidueBrauerBasicSet.IsIntegralBasicSet
      (fun i => Fin (selectedCharacter i).realization.degree → R.field) R.representation r
        (selectedClass (S := S)))
    (ρ : Irr G) (hρ : ρ ∈ B) (hinv : ∀ g n, ρ (a g n) = ρ n) :
    ∃ c : Class E G, c ∈ S ∧ (∀ g : P, automorphism (a g) c = c) ∧
      ¬ p ∣ decompositionWeightAfterExtension O k E
        (R.representation (selectedElement B ρ hρ)) c := by
  let := selectedAction a B hB
  exact R.exists_fixed_coefficient_of_basicSet a
    (fun g i n => (selectedCharacter_smul_apply a B hB g i n).symm)
    hP hℓ system hlattice r htrace S hS hbase
    (selectedElement B ρ hρ) (selectedElement_fixed_of_invariant a B hB ρ hρ hinv)

end Feit.SelectedOrdinaryFixedCoefficient
