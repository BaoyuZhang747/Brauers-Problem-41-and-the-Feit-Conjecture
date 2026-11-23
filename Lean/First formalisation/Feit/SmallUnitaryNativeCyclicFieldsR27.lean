import Feit.CyclicCentreInnerMatchedPairR12
import Feit.SmallUnitaryTwentiethFieldJoinR27

/-! Native lower-field evaluation for the rational U4 cases.
The full centralizer factor is retained. Original table, covering-group,
upper-character and power-compatibility identifications are separate. -/

noncomputable section
namespace Feit.SmallUnitaryNativeCyclicFieldsR27

open FiniteCyclicCarrier FiniteCyclicMatching

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)

theorem fields_of_primitive_double (h : E) (c : ℂˣ)
    (hrational : ρ.field = ⊥)
    (horder : orderOf (QuotientGroup.mk' T h) = 2)
    (m : ℕ) (hm : 0 < m) (hc : IsPrimitiveRoot (c : ℂ) (2 * m)) :
    valueField (Subgroup.centralizer (T : Set E))
        (FiniteCyclicCentralCharacter.line T hZT ρ) c = cyclotomicField (2 * m) ∧
      baseField T hZT ρ h c = cyclotomicField m := by
  have hν : characterField (fun z =>
      (FiniteCyclicCentralCharacter.line T hZT ρ z : ℂ)) = ⊥ := by
    apply le_antisymm
    · simpa only [hrational] using FiniteCyclicCentralCharacter.line_field_le T hZT ρ
    · exact bot_le
  have hm2 : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have hc2 : IsPrimitiveRoot ((c : ℂ) ^ 2) m := IsPrimitiveRoot.pow hm2 hc rfl
  constructor
  · change characterField (fun z =>
        (FiniteCyclicCentralCharacter.line T hZT ρ z : ℂ)) ⊔
      IntermediateField.adjoin ℚ {(c : ℂ)} = cyclotomicField (2 * m)
    rw [hν, bot_sup_eq]
    exact (cyclotomicField_eq_adjoin_primitiveRoot hm2 hc).symm
  · change characterField (fun z =>
        (FiniteCyclicCentralCharacter.line T hZT ρ z : ℂ)) ⊔
      IntermediateField.adjoin ℚ {((c ^ orderOf (QuotientGroup.mk' T h) : ℂˣ) : ℂ)} =
        cyclotomicField m
    rw [horder, Units.val_pow_eq_pow_val, hν, bot_sup_eq]
    exact (cyclotomicField_eq_adjoin_primitiveRoot hm hc2).symm

theorem pair_field_of_order_eight (h : E) (c : ℂˣ)
    (hrational : ρ.field = ⊥)
    (horder : orderOf (QuotientGroup.mk' T h) = 2)
    (hc : IsPrimitiveRoot (c : ℂ) 8)
    (X : CharacterExtensions T (Irr.ofOrdinary ρ)) (a : ℂ) (ha : a ^ 2 = -2)
    (hX : X.val.field = IntermediateField.adjoin ℚ {a}) :
    baseField T hZT ρ h c ⊔ X.val.field =
      valueField (Subgroup.centralizer (T : Set E))
        (FiniteCyclicCentralCharacter.line T hZT ρ) c := by
  obtain ⟨hv, hk⟩ := fields_of_primitive_double T hZT ρ h c hrational horder 4
    (by decide) hc
  rw [hk, hX, hv]
  exact SmallUnitaryEighthFieldJoinR27.four_sup_adjoin_of_sq_neg_two a ha

theorem pair_field_of_order_twenty (h : E) (c : ℂˣ)
    (hrational : ρ.field = ⊥)
    (horder : orderOf (QuotientGroup.mk' T h) = 2)
    (hc : IsPrimitiveRoot (c : ℂ) 20)
    (X : CharacterExtensions T (Irr.ofOrdinary ρ)) (a : ℂ) (ha : a ^ 2 = -5)
    (hX : X.val.field = IntermediateField.adjoin ℚ {a}) :
    baseField T hZT ρ h c ⊔ X.val.field =
      valueField (Subgroup.centralizer (T : Set E))
        (FiniteCyclicCentralCharacter.line T hZT ρ) c := by
  obtain ⟨hv, hk⟩ := fields_of_primitive_double T hZT ρ h c hrational horder 10
    (by decide) hc
  rw [hk, hX, hv]
  have hj := SmallUnitaryTwentiethFieldJoinR27.five_sup_adjoin_of_sq_neg_five a ha
  apply le_antisymm
  · apply sup_le
    · exact cyclotomicField_le_of_dvd (by decide : 10 ∣ 20)
    · rw [← hj]
      exact le_sup_right
  · rw [← hj]
    exact sup_le_sup (cyclotomicField_le_of_dvd (by decide : 5 ∣ 10)) le_rfl

end Feit.SmallUnitaryNativeCyclicFieldsR27
