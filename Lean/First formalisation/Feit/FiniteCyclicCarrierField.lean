import Feit.FiniteCyclicCarrier
import Feit.CharacterField

/-! Exact value fields on the genuine carriers Z<h> and Z<h^b>.
The field equality is derived from actual generators and character values. -/

noncomputable section
namespace Feit.FiniteCyclicCarrier

variable {E : Type*} [Group E] (Z : Subgroup E) [Z.Normal] (h : E)

def valueField (ν : Z →* ℂˣ) (c : ℂˣ) : IntermediateField ℚ ℂ :=
  characterField (fun z => (ν z : ℂ)) ⊔ IntermediateField.adjoin ℚ {(c : ℂ)}

theorem field_carrier (Y : carrier Z h →* ℂˣ) :
    characterField (fun x => (Y x : ℂ)) =
      valueField Z (Y.comp (Subgroup.inclusion (le_carrier Z h))) (Y (generator Z h)) := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro x
    obtain ⟨z, n, he⟩ := exists_zpow Z h x
    have heH : Subgroup.inclusion (le_carrier Z h) z * generator Z h ^ n = x := Subtype.ext he
    rw [← heH, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
    apply IntermediateField.mul_mem
    · exact (show characterField (fun z => (Y (Subgroup.inclusion (le_carrier Z h) z) : ℂ)) ≤
        valueField Z (Y.comp (Subgroup.inclusion (le_carrier Z h))) (Y (generator Z h)) from le_sup_left)
        (mem_characterField _ z)
    · apply (valueField Z (Y.comp (Subgroup.inclusion (le_carrier Z h)))
        (Y (generator Z h))).toSubfield.zpow_mem
      exact (show IntermediateField.adjoin ℚ {(Y (generator Z h) : ℂ)} ≤
        valueField Z (Y.comp (Subgroup.inclusion (le_carrier Z h))) (Y (generator Z h)) from le_sup_right)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  · apply sup_le
    · exact characterField_comp_le (fun x => (Y x : ℂ)) (Subgroup.inclusion (le_carrier Z h))
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact mem_characterField (fun x => (Y x : ℂ)) (generator Z h)

variable (ν : Z →* ℂˣ) (c : ℂˣ)
  (hinv : ∀ z : Z, ν (conjugationAction Z h z) = ν z)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Z, c ^ j = ν ⟨h ^ j, hj⟩)

theorem line_field : characterField (fun x => (line Z h ν c hinv hpower x : ℂ)) =
    valueField Z ν c := by
  rw [field_carrier, line_generator]
  congr 1
  apply MonoidHom.ext
  exact line_subgroup Z h ν c hinv hpower

theorem powerCarrier_le (b : ℕ) : carrier Z (h ^ b) ≤ carrier Z h :=
  sup_le (le_carrier Z h) (Subgroup.zpowers_le.mpr ((carrier Z h).pow_mem (generator_mem Z h) b))

def powerLine (Y : carrier Z h →* ℂˣ) (b : ℕ) : carrier Z (h ^ b) →* ℂˣ :=
  Y.comp (Subgroup.inclusion (powerCarrier_le Z h b))

@[simp] theorem powerLine_generator (Y : carrier Z h →* ℂˣ) (b : ℕ) :
    powerLine Z h Y b (generator Z (h ^ b)) = Y (generator Z h) ^ b := by
  change Y (generator Z h ^ b) = _
  rw [map_pow]

@[simp] theorem powerLine_subgroup (Y : carrier Z h →* ℂˣ) (b : ℕ) (z : Z) :
    powerLine Z h Y b (Subgroup.inclusion (le_carrier Z (h ^ b)) z) =
      Y (Subgroup.inclusion (le_carrier Z h) z) := rfl

theorem powerLine_field (Y : carrier Z h →* ℂˣ) (b : ℕ) :
    characterField (fun x => (powerLine Z h Y b x : ℂ)) =
      valueField Z (Y.comp (Subgroup.inclusion (le_carrier Z h))) (Y (generator Z h) ^ b) := by
  rw [field_carrier, powerLine_generator]
  rfl

theorem line_power_field (b : ℕ) :
    characterField (fun x => (powerLine Z h (line Z h ν c hinv hpower) b x : ℂ)) =
      valueField Z ν (c ^ b) := by
  rw [powerLine_field, line_generator]
  congr 1
  apply MonoidHom.ext
  exact line_subgroup Z h ν c hinv hpower

end Feit.FiniteCyclicCarrier
