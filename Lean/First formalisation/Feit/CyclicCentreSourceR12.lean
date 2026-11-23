import Feit.CyclicCentreInnerMatchedPairR12

/-! The full cyclic-centre construction only requires faithfulness on the
actual centre. Its cyclicity follows, and quasisimplicity is unnecessary
beyond the stated noncommutativity. -/
noncomputable section
namespace Feit.CyclicCentreSourceR12
open FiniteCyclicCarrier

variable {G : Type*} [Group G] [Finite G]

theorem center_isCyclic (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.centralCharacter) :
    IsCyclic (Subgroup.center G) := by
  letI : IsCyclic rho.centralCharacter.range :=
    linearCharacter_range_cyclic rho.centralCharacter
  apply isCyclic_of_injective rho.centralCharacter.rangeRestrict
  intro x y h
  exact hfaithful (congrArg Subtype.val h)

theorem exists_realization (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hnonabelian : ¬ IsMulCommutative G)
    (x : G) (m : ℕ) (horder : orderOf x = m)
    (hfield : rho.field ≤ cyclotomicField m) (hBrauer : BrauerRealisationInput G) :
    ∃ D : CyclotomicMatchedPairRealization G rho (innerAutomorphisms G),
      D.ambient = G ∧ HEq D.lower (carrier (Subgroup.center G) x) ∧
      D.pair.lowerDimension = 1 ∧ D.pair.alpha.degree = 1 ∧
      D.pair.alpha.field = cyclotomicField (Nat.lcm m (Nat.card (Subgroup.center G))) := by
  letI : IsCyclic (Subgroup.center G) := center_isCyclic rho hfaithful
  exact CyclicCentreInnerMatchedPairR12.exists_realization
    rho hfaithful hnonabelian x m horder hfield hBrauer

end Feit.CyclicCentreSourceR12
