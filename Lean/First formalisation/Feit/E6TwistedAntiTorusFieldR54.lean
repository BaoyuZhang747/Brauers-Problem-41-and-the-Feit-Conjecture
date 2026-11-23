import Feit.E6TwistedAntiLowerFieldR54
import Feit.LinearCharacterFifthFieldR21
import Feit.FiniteAdditiveCharacterFieldR2

/-! The original ANTI7 odd-index attachment for the SAME torus line.
The actual normal subgroup and line order remain internal geometric data.
The finite power bijection is applied to the existing image of beta, not
to a replacement character. No lower field equality is an input. -/
noncomputable section
namespace Feit.E6TwistedAntiTorusFieldR54

variable {G : Type*} [Group G] [Finite G]

theorem restriction_value_range (H : Subgroup G) [H.Normal] (beta : G →* ℂˣ)
    (hc : (orderOf beta).Coprime H.index) :
    Set.range (fun x : H => (beta x : ℂ)) = Set.range (fun x => (beta x : ℂ)) := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro z ⟨x, rfl⟩
    have hc' : (Nat.card beta.range).Coprime H.index := by
      rw [LinearCharacterFifthFieldR21.image_card_eq_orderOf]
      exact hc
    obtain ⟨y, hy⟩ := hc'.pow_left_bijective.2 (beta.rangeRestrict x)
    obtain ⟨g, rfl⟩ := beta.rangeRestrict_surjective y
    have h : beta g ^ H.index = beta x := congrArg Subtype.val hy
    refine ⟨⟨g ^ H.index, H.pow_index_mem g⟩, ?_⟩
    change (beta (g ^ H.index) : ℂ) = (beta x : ℂ)
    rw [map_pow]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) h

theorem line_field (beta : G →* ℂˣ) :
    characterField (fun x => (beta x : ℂ)) = cyclotomicField (orderOf beta) := by
  rw [linearCharacter_field_eq_cyclotomic,
    LinearCharacterFifthFieldR21.image_card_eq_orderOf]

theorem restriction_field (H : Subgroup G) [H.Normal] (beta : G →* ℂˣ)
    (hc : (orderOf beta).Coprime H.index) :
    characterField (fun x : H => (beta x : ℂ)) = cyclotomicField (orderOf beta) := by
  have hr : characterField (fun x : H => (beta x : ℂ)) =
      characterField (fun x => (beta x : ℂ)) := by
    unfold characterField
    rw [restriction_value_range H beta hc]
  exact hr.trans (line_field beta)

theorem odd_index_coprime (H : Subgroup G) (beta : G →* ℂˣ)
    (hodd : Odd H.index) (horder : orderOf beta = 2 ∨ orderOf beta = 4) :
    (orderOf beta).Coprime H.index := by
  rcases horder with h | h
  · simpa only [h] using hodd.coprime_two_left
  · have hc := hodd.coprime_two_left.pow_left 2
    simpa only [h, show 2 ^ 2 = (4 : ℕ) from rfl] using hc

theorem quadratic_restriction_field (H : Subgroup G) [H.Normal] (beta : G →* ℂˣ)
    (hodd : Odd H.index) (horder : orderOf beta = 2) :
    characterField (fun x : H => (beta x : ℂ)) = ⊥ := by
  rw [restriction_field H beta (odd_index_coprime H beta hodd (Or.inl horder)),
    horder, FiniteAdditiveCharacterFieldR2.cyclotomic_two]

theorem quartic_restriction_field (H : Subgroup G) [H.Normal] (beta : G →* ℂˣ)
    (hodd : Odd H.index) (horder : orderOf beta = 4) :
    characterField (fun x : H => (beta x : ℂ)) = IntermediateField.adjoin ℚ {Complex.I} := by
  rw [restriction_field H beta (odd_index_coprime H beta hodd (Or.inr horder)), horder]
  exact cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 4) Complex.isPrimitiveRoot_I

theorem intersection_field (S T : Subgroup G) [S.Normal] (beta : T →* ℂˣ)
    (hodd : Odd (S.comap T.subtype).index)
    (horder : orderOf beta = 2 ∨ orderOf beta = 4) :
    characterField (fun x : (T ⊓ S : Subgroup G) =>
      (beta (Subgroup.inclusion inf_le_left x) : ℂ)) = cyclotomicField (orderOf beta) := by
  have heq : characterField (fun x : (T ⊓ S : Subgroup G) =>
      (beta (Subgroup.inclusion inf_le_left x) : ℂ)) =
      characterField (fun x : S.comap T.subtype => (beta x : ℂ)) := by
    apply le_antisymm <;> apply characterField_mono_range
    · rintro z ⟨x, rfl⟩
      exact ⟨⟨⟨x, x.property.1⟩, x.property.2⟩, rfl⟩
    · rintro z ⟨x, rfl⟩
      exact ⟨⟨x.val.val, x.val.property, x.property⟩, rfl⟩
  exact heq.trans (restriction_field (S.comap T.subtype) beta
    (odd_index_coprime (S.comap T.subtype) beta hodd horder))

open CyclicNormCarrier in
theorem same_lower_fields (D S T : Subgroup G) [S.Normal] (g : G) (hSD : S ≤ D)
    (hnorm : g ∈ Subgroup.normalizer (T : Set G)) (hinter : carrier T g ⊓ D = T)
    (beta : T →* ℂˣ) (hodd : Odd (S.comap T.subtype).index)
    (horder : orderOf beta = 2 ∨ orderOf beta = 4) (Y : carrier T g →* ℂˣ)
    (hT : ∀ t : T, Y (Subgroup.inclusion (le_carrier T g) t) = beta t)
    (hg : Y (generator T g) = 1) :
    characterField (fun x => (Y x : ℂ)) = cyclotomicField (orderOf beta) ∧
    characterField (fun x : (S ⊓ carrier T g : Subgroup G) =>
      (Y (Subgroup.inclusion inf_le_right x) : ℂ)) = cyclotomicField (orderOf beta) := by
  exact ⟨(E6TwistedAntiLowerFieldR54.carrier_line_field T g hnorm beta Y hT hg).trans
      (line_field beta),
    (E6TwistedAntiLowerFieldR54.normal_restriction_field D S T g hSD hinter beta Y hT).trans
      (intersection_field S T beta hodd horder)⟩

end Feit.E6TwistedAntiTorusFieldR54
