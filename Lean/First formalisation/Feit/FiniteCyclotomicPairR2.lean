import Feit.FiniteCyclotomicRealisation

/-! Two actual prescribed ordinary representations, possibly of different
finite groups, have one constructed finite cyclotomic coefficient field.
The field contains roots of both group orders. Only the existing published
Brauer realization inputs are external; neither a coefficient model nor any
block support is a premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclotomicPairR2

variable {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]

structure Data (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H) where
  index : ℕ
  index_pos : 0 < index
  upper_card_dvd : Nat.card G ∣ index
  lower_card_dvd : Nat.card H ∣ index
  upper : Representation (cyclotomicField index) G (Fin χ.degree → cyclotomicField index)
  lower : Representation (cyclotomicField index) H (Fin ψ.degree → cyclotomicField index)
  upperEquiv : Representation.Equiv χ.representation
    (coordinateScalarExtension (cyclotomicField index).subtype upper)
  lowerEquiv : Representation.Equiv ψ.representation
    (coordinateScalarExtension (cyclotomicField index).subtype lower)

theorem data_nonempty (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) : Nonempty (Data χ ψ) := by
  let R := hG.realise χ
  let S := hH.realise ψ
  obtain ⟨a, ha, hGa, hRa⟩ := R.exists_finite_matrix_field
  obtain ⟨b, hb, hHb, hSb⟩ := S.exists_finite_matrix_field
  let m := Nat.lcm (Nat.lcm a b) (Nat.lcm (Nat.card G) (Nat.card H))
  have hm : 0 < m := Nat.lcm_pos (Nat.lcm_pos ha hb) (Nat.lcm_pos Nat.card_pos Nat.card_pos)
  have ham : a ∣ m := (Nat.dvd_lcm_left a b).trans (Nat.dvd_lcm_left _ _)
  have hbm : b ∣ m := (Nat.dvd_lcm_right a b).trans (Nat.dvd_lcm_left _ _)
  have hGm : Nat.card G ∣ m :=
    (Nat.dvd_lcm_left (Nat.card G) (Nat.card H)).trans (Nat.dvd_lcm_right _ _)
  have hHm : Nat.card H ∣ m :=
    (Nat.dvd_lcm_right (Nat.card G) (Nat.card H)).trans (Nat.dvd_lcm_right _ _)
  let R' := R.finiteRealisationOfCoefficients m hm (hGa.trans ham)
    (fun g i j => cyclotomicField_le_of_dvd ham (hRa g i j))
  let S' := S.finiteRealisationOfCoefficients m hm (hHb.trans hbm)
    (fun h i j => cyclotomicField_le_of_dvd hbm (hSb h i j))
  exact ⟨⟨m, hm, hGm, hHm, R'.representation, S'.representation, R'.equivalence, S'.equivalence⟩⟩

def build (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) : Data χ ψ :=
  Classical.choice (data_nonempty χ ψ hG hH)

namespace Data

variable {χ : OrdinaryIrreducibleCharacter G} {ψ : OrdinaryIrreducibleCharacter H}
  (D : Data χ ψ)

abbrev field : IntermediateField ℚ ℂ := cyclotomicField D.index

instance field_numberField : NumberField D.field := by
  let : NeZero D.index := ⟨D.index_pos.ne'⟩
  exact { to_charZero := inferInstance
          to_finiteDimensional := cyclotomicField_finiteDimensional D.index }

instance field_isCyclotomic : IsCyclotomicExtension {D.index} ℚ D.field := by
  let : NeZero D.index := ⟨D.index_pos.ne'⟩
  exact cyclotomicField_isCyclotomicExtension D.index

omit [Finite G] [Finite H] in
theorem upper_affords (g : G) : (D.upper.character g : ℂ) = χ.character g := by
  have h := congrFun (Representation.char_iso D.upperEquiv) g
  rw [coordinateScalarExtension_character] at h
  exact h.symm

omit [Finite G] [Finite H] in
theorem lower_affords (h : H) : (D.lower.character h : ℂ) = ψ.character h := by
  have he := congrFun (Representation.char_iso D.lowerEquiv) h
  rw [coordinateScalarExtension_character] at he
  exact he.symm

omit [Finite G] [Finite H] in
theorem field_le_closure : D.field ≤ cyclotomicClosure :=
  cyclotomicField_le_closure D.index_pos

end Data

theorem build_upper_affords (χ : Irr G) (ψ : Irr H)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) (g : G) :
    ((build χ.realization ψ.realization hG hH).upper.character g : ℂ) = χ g :=
  ((build χ.realization ψ.realization hG hH).upper_affords g).trans
    (congrFun χ.realization_character g)

theorem build_lower_affords (χ : Irr G) (ψ : Irr H)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) (h : H) :
    ((build χ.realization ψ.realization hG hH).lower.character h : ℂ) = ψ h :=
  ((build χ.realization ψ.realization hG hH).lower_affords h).trans
    (congrFun ψ.realization_character h)

end Feit.FiniteCyclotomicPairR2
