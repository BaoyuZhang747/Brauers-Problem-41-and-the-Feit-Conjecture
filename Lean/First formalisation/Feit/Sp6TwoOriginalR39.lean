import Feit.RationalInnerMatchedPairR2
import Feit.CyclicCentreSourceR12
import Feit.SmallUnitaryTwentiethFieldJoinR27

/-! WORK only: the two literal field cases in cla:sp6-two-cover.
The table census, actual cover, full automorphism group and chosen order-20
element are original source attachments, not conclusions assumed here.
No new cyclic-carrier or field theory is introduced. -/
noncomputable section
namespace Feit.Sp6TwoOriginalR39

variable {T : Type*} [Group T] [Finite T] [Nontrivial T] [Group.IsPerfect T]

/-- The original rational and faithful square-minus-five cases use the same
upper character and the retained inner-action constructors. -/
theorem original_cases (rho : OrdinaryIrreducibleCharacter T)
    (haut : innerAutomorphisms T = ⊤)
    (hcenter : Nat.card (Subgroup.center T) = 2)
    (x : T) (hx : orderOf x = 20)
    (hcases : rho.field = ⊥ ∨
      (Function.Injective rho.representation ∧
        ∃ a : ℂ, a ^ 2 = -5 ∧ rho.field = IntermediateField.adjoin ℚ {a}))
    (hBrauer : BrauerRealisationInput T) :
    ∃ P : CyclotomicMatchedPairRealization T rho (⊤ : Subgroup (MulAut T)),
      P.ambient = T ∧
        ((HEq P.lower (Subgroup.center T) ∧ P.pair.alpha.field = ⊥) ∨
          (HEq P.lower (FiniteCyclicCarrier.carrier (Subgroup.center T) x) ∧
            P.pair.alpha.field = cyclotomicField 20)) := by
  rw [← haut]
  have hnonabelian : ¬ IsMulCommutative T :=
    Group.IsPerfect.not_isMulCommutative (G := T)
  rcases hcases with hrational | ⟨hfaithful, a, ha, hfield⟩
  · have hproper : Subgroup.center T < ⊤ := by
      simpa only [RationalInnerMatchedPairR2.identity_carrier] using
        CyclicCentreInnerMatchedPairR12.carrier_proper (1 : T) hnonabelian
    let P := RationalInnerMatchedPairR2.realization rho hrational hproper hBrauer
    refine ⟨P, rfl, Or.inl ⟨?_, ?_⟩⟩
    · exact heq_of_eq
        (RationalInnerMatchedPairR2.realization_lower rho hrational hproper hBrauer)
    · exact RationalInnerMatchedPairR2.realization_lower_field
        rho hrational hproper hBrauer
  · have hfaithfulZ : Function.Injective rho.centralCharacter :=
      rho.centralCharacter_injective_iff.mpr (hfaithful.comp Subtype.val_injective)
    have hfield20 : rho.field ≤ cyclotomicField 20 := by
      rw [hfield, ← SmallUnitaryTwentiethFieldJoinR27.five_sup_adjoin_of_sq_neg_five a ha]
      exact le_sup_right
    obtain ⟨P, hP, hL, hdim, hdegree, hK⟩ :=
      CyclicCentreSourceR12.exists_realization rho hfaithfulZ hnonabelian
        x 20 hx hfield20 hBrauer
    have hK20 : P.pair.alpha.field = cyclotomicField 20 := by
      simpa only [hcenter, show Nat.lcm 20 2 = 20 from by decide] using hK
    exact ⟨P, hP, Or.inr ⟨hL, hK20⟩⟩

end Feit.Sp6TwoOriginalR39
