import Feit.E7MixedOriginalIndexR49
import Feit.SmallUnitaryTwelfthFieldJoinR27
import Feit.CharacterTypes

/-! The stated original E7 proposition supplies Q(sqrt(3)) for chi,
the 24*2^a*p bound for the SAME upper X, and rational values of X on
the actual middle subgroup. These facts imply the exact mixed-construction
field inputs for B=lcm(24,2(p-1)); no target containment is supplied.
The original restriction and middle maps remain literal parameters. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalPropositionFieldsR49

theorem original_field_inputs
    (p a : ℕ) {D S A M : Type*}
    (chi : D → ℂ) (rho : S → ℂ) (X : A → ℂ)
    (restriction : S → D) (middle : M → A)
    (hchi : characterField chi = IntermediateField.adjoin ℚ {(Real.sqrt 3 : ℂ)})
    (hrestriction : ∀ s, chi (restriction s)=rho s)
    (hX : characterField X ≤ cyclotomicField (24*2^a*p))
    (hmiddle : ∀ m, X (middle m)∈(⊥ : IntermediateField ℚ ℂ)) :
    characterField chi ≤ cyclotomicField (E7MixedOriginalIndexR49.index p*p) ∧
    characterField rho ≤ cyclotomicField (E7MixedOriginalIndexR49.index p*p) ∧
    characterField X ≤ cyclotomicField (E7MixedOriginalIndexR49.index p*2^a*p) ∧
    ∀ m, X (middle m)∈cyclotomicField (E7MixedOriginalIndexR49.index p*p) := by
  have h12 : IntermediateField.adjoin ℚ {(Real.sqrt 3 : ℂ)} ≤ cyclotomicField 12 := by
    rw [←SmallUnitaryTwelfthFieldJoinR27.real_sqrt_three_join]
    exact le_sup_right
  have hdiv : 12∣E7MixedOriginalIndexR49.index p*p :=
    (by decide : 12∣24).trans ((E7MixedOriginalIndexR49.twenty_four_dvd p).trans
      (dvd_mul_right (E7MixedOriginalIndexR49.index p) p))
  have hchiK : characterField chi ≤ cyclotomicField (E7MixedOriginalIndexR49.index p*p) := by
    rw [hchi]
    exact h12.trans (cyclotomicField_le_of_dvd hdiv)
  refine ⟨hchiK,?_,?_,?_⟩
  · apply characterField_le_iff.mpr
    intro s
    rw [←hrestriction s]
    exact hchiK (mem_characterField chi (restriction s))
  · exact hX.trans (cyclotomicField_le_of_dvd
      (Nat.mul_dvd_mul_right
        (Nat.mul_dvd_mul_right (E7MixedOriginalIndexR49.twenty_four_dvd p) (2^a)) p))
  · intro m
    exact (show (⊥ : IntermediateField ℚ ℂ) ≤
      cyclotomicField (E7MixedOriginalIndexR49.index p*p) from bot_le) (hmiddle m)

theorem original_irr_field_inputs
    (p a : ℕ) {D S A M : Type*} [Group D] [Group S] [Group A]
    (chi : Irr D) (rho : Irr S) (X : Irr A)
    (restriction : S → D) (middle : M → A)
    (hchi : chi.field = IntermediateField.adjoin ℚ {(Real.sqrt 3 : ℂ)})
    (hrestriction : ∀ s, chi (restriction s)=rho s)
    (hX : X.field ≤ cyclotomicField (24*2^a*p))
    (hmiddle : ∀ m, X (middle m)∈(⊥ : IntermediateField ℚ ℂ)) :
    chi.field ≤ cyclotomicField (E7MixedOriginalIndexR49.index p*p) ∧
    rho.field ≤ cyclotomicField (E7MixedOriginalIndexR49.index p*p) ∧
    X.field ≤ cyclotomicField (E7MixedOriginalIndexR49.index p*2^a*p) ∧
    ∀ m, X (middle m)∈cyclotomicField (E7MixedOriginalIndexR49.index p*p) :=
  original_field_inputs p a chi rho X restriction middle hchi hrestriction hX hmiddle

#check original_field_inputs
#check original_irr_field_inputs
end Feit.E7MixedOriginalPropositionFieldsR49
