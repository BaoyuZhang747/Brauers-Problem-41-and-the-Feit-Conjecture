import Feit.Ordinary
import Feit.CyclotomicGalois
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Value fields of external tensor characters

The finite product of ordinary character values on independent coordinates
generates the compositum of the individual value fields. The reverse inclusion
is proved by evaluating on a single coordinate and dividing by the nonzero
integer product of the remaining degrees. In particular positive tensor powers
preserve the value field; the empty product generates only the rational field.

The final declarations also identify the two-factor function with the trace
character of the actual external tensor product representation. No tensor
irreducibility or wreath-product extension is asserted here.
-/

noncomputable section

open scoped BigOperators TensorProduct

namespace Feit

universe u v w

section Family

variable {ι : Type u} [Fintype ι] {G : ι → Type v} [∀ i, Group (G i)]

local instance tensorCharacterFieldsDecidableEq : DecidableEq ι := Classical.decEq _

/-- The character-value product on the direct product of the factor groups. -/
def tensorProductCharacter (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)) :
    (∀ i, G i) → ℂ :=
  fun g => ∏ i, (χ i).character (g i)

/-- The integer scaling factor when only coordinate `i` varies. -/
def otherCoordinateDegree (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)) (i : ι) : ℕ :=
  letI := Classical.decEq ι
  ∏ j ∈ Finset.univ.erase i, (χ j).degree

theorem otherCoordinateDegree_pos
    (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)) (i : ι) :
    0 < otherCoordinateDegree χ i := by
  classical
  apply Nat.pos_of_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun j _ => (χ j).degree_pos.ne'

/-- Restricting the value product to one coordinate recovers that factor,
multiplied by the product of all other degrees. -/
theorem tensorProductCharacter_one_coordinate
    (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)) (i : ι) (g : G i) :
    tensorProductCharacter χ (Function.update (fun j => (1 : G j)) i g) =
      (otherCoordinateDegree χ i : ℂ) * (χ i).character g := by
  classical
  unfold tensorProductCharacter
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  unfold otherCoordinateDegree
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  exact (χ j).character_one

/-- The field of the product character is precisely the compositum of the
factor fields, including an empty family. -/
theorem characterField_tensorProductCharacter
    (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)) :
    characterField (tensorProductCharacter χ) = ⨆ i, (χ i).field := by
  classical
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro g
    apply IntermediateField.prod_mem
    intro i _
    exact (le_iSup (fun i => (χ i).field) i) (mem_characterField (χ i).character (g i))
  · apply iSup_le
    intro i
    exact characterField_le_of_homogeneous_restriction
      (tensorProductCharacter χ) (χ i).character
      (fun g => Function.update (fun j => (1 : G j)) i g)
      (q := (otherCoordinateDegree χ i : ℚ))
      (Nat.cast_ne_zero.mpr (otherCoordinateDegree_pos χ i).ne')
      (fun g => by simpa using tensorProductCharacter_one_coordinate χ i g)

end Family

section Power

variable {G : Type v} [Group G]

/-- The value function of an external tensor power, on independent coordinates. -/
def tensorPowerCharacter (χ : OrdinaryIrreducibleCharacter G) (d : ℕ) :
    (Fin d → G) → ℂ :=
  tensorProductCharacter (fun _ : Fin d => χ)

/-- A positive external tensor power has exactly the original value field. -/
theorem characterField_tensorPowerCharacter
    (χ : OrdinaryIrreducibleCharacter G) {d : ℕ} (hd : 0 < d) :
    characterField (tensorPowerCharacter χ d) = χ.field := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simpa [tensorPowerCharacter] using
    characterField_tensorProductCharacter (fun _ : Fin d => χ)

@[simp]
theorem tensorPowerCharacter_zero (χ : OrdinaryIrreducibleCharacter G) :
    tensorPowerCharacter χ 0 = fun _ => 1 := by
  funext g
  simp [tensorPowerCharacter, tensorProductCharacter]

/-- The zero-fold external tensor power has rational value field. -/
@[simp]
theorem characterField_tensorPowerCharacter_zero (χ : OrdinaryIrreducibleCharacter G) :
    characterField (tensorPowerCharacter χ 0) = ⊥ := by
  simpa only [tensorPowerCharacter, iSup_of_empty] using
    characterField_tensorProductCharacter (fun _ : Fin 0 => χ)

end Power

section TwoFactors

variable {G : Type v} {H : Type w} [Group G] [Group H]

/-- The value field of two independent ordinary characters is their compositum. -/
theorem characterField_external_product
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H) :
    characterField (fun gh : G × H => χ.character gh.1 * ψ.character gh.2) =
      χ.field ⊔ ψ.field := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro gh
    exact (χ.field ⊔ ψ.field).mul_mem
      ((show χ.field ≤ χ.field ⊔ ψ.field from le_sup_left)
        (mem_characterField χ.character gh.1))
      ((show ψ.field ≤ χ.field ⊔ ψ.field from le_sup_right)
        (mem_characterField ψ.character gh.2))
  · apply sup_le
    · apply characterField_le_of_homogeneous_restriction
        (fun gh : G × H => χ.character gh.1 * ψ.character gh.2)
        χ.character (fun g => (g, 1))
        (q := (ψ.degree : ℚ)) (Nat.cast_ne_zero.mpr ψ.degree_pos.ne')
      intro g
      simp [mul_comm]
    · apply characterField_le_of_homogeneous_restriction
        (fun gh : G × H => χ.character gh.1 * ψ.character gh.2)
        ψ.character (fun h => (1, h))
        (q := (χ.degree : ℚ)) (Nat.cast_ne_zero.mpr χ.degree_pos.ne')
      intro h
      simp

/-- The actual complex external tensor product representation. -/
def externalTensorRepresentation
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H) :
    Representation ℂ (G × H)
      ((Fin χ.degree → ℂ) ⊗[ℂ] (Fin ψ.degree → ℂ)) :=
  Representation.tprod (χ.representation.comp (MonoidHom.fst G H))
    (ψ.representation.comp (MonoidHom.snd G H))

/-- Its trace is the independent product of the two character values. -/
theorem externalTensorRepresentation_character
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H) :
    (externalTensorRepresentation χ ψ).character =
      fun gh => χ.character gh.1 * ψ.character gh.2 := by
  rw [externalTensorRepresentation, Representation.char_tensor]
  rfl

/-- The actual external tensor representation has the compositum value field. -/
theorem characterField_externalTensorRepresentation
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H) :
    characterField (externalTensorRepresentation χ ψ).character = χ.field ⊔ ψ.field := by
  rw [externalTensorRepresentation_character]
  exact characterField_external_product χ ψ

end TwoFactors

end Feit
