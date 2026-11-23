import Feit.FiniteTensorDecomposition
import Feit.Induction

/-! # Literal induction across one factor of an actual product group

The normalized finite character sum proves the identity for the actual
external tensor inducing character. Conjugacy invariance and the exact
subgroup cardinality discharge the second-factor sum; no factorization
of the induced function is assumed.
-/

noncomputable section
namespace Feit.ConductorWidth

open scoped BigOperators

variable {G H : Type*} [Group G] [Group H]

def productInducingEquiv (P : Subgroup G) : (P.prod (⊤ : Subgroup H)) ≃* P × H where
  toFun x := (⟨x.val.1, x.property.1⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), x.1.property, Subgroup.mem_top _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [Finite G] [Finite H] (P : Subgroup G)

def productInducingCharacter (β : OrdinaryIrreducibleCharacter P)
    (γ : OrdinaryIrreducibleCharacter H) :
    OrdinaryIrreducibleCharacter (P.prod (⊤ : Subgroup H)) :=
  (β.externalTensor γ).pullbackOfEquiv (productInducingEquiv P)

@[simp] theorem productInducingCharacter_character
    (β : OrdinaryIrreducibleCharacter P) (γ : OrdinaryIrreducibleCharacter H)
    (x : P.prod (⊤ : Subgroup H)) :
    (productInducingCharacter P β γ).character x =
      β.character ⟨x.val.1, x.property.1⟩ * γ.character x.val.2 :=
  OrdinaryIrreducibleCharacter.externalTensor_character β γ _ _

theorem inductionSummand_product (β : OrdinaryIrreducibleCharacter P)
    (γ : OrdinaryIrreducibleCharacter H) (g x : G) (h y : H) :
    inductionSummand (P.prod (⊤ : Subgroup H))
      (productInducingCharacter P β γ).character (g, h) (x, y) =
      inductionSummand P β.character g x * γ.character h := by
  classical
  have hconj : γ.character (y⁻¹ * h * y) = γ.character h := by
    simpa only [inv_inv] using γ.character_conj h y⁻¹
  by_cases hx : x⁻¹ * g * x ∈ P
  · have hxy : (x, y)⁻¹ * (g, h) * (x, y) ∈ P.prod (⊤ : Subgroup H) :=
      ⟨hx, Subgroup.mem_top _⟩
    rw [inductionSummand, dif_pos hxy, inductionSummand, dif_pos hx,
      productInducingCharacter_character]
    exact congrArg (β.character ⟨x⁻¹ * g * x, hx⟩ * ·) hconj
  · have hxy : (x, y)⁻¹ * (g, h) * (x, y) ∉ P.prod (⊤ : Subgroup H) :=
      fun h => hx h.1
    rw [inductionSummand, dif_neg hxy, inductionSummand, dif_neg hx, zero_mul]

theorem induced_product_character (β : OrdinaryIrreducibleCharacter P)
    (γ : OrdinaryIrreducibleCharacter H) (g : G) (h : H) :
    inducedCharacterFunction (P.prod (⊤ : Subgroup H))
      (productInducingCharacter P β γ).character (g, h) =
      inducedCharacterFunction P β.character g * γ.character h := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  have hinst : Fintype.ofFinite (G × H) = (inferInstance : Fintype (G × H)) :=
    Subsingleton.elim _ _
  have hcard : Nat.card (P.prod (⊤ : Subgroup H)) = Nat.card P * Nat.card H :=
    (Nat.card_congr (productInducingEquiv (H := H) P).toEquiv).trans (Nat.card_prod P H)
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold inducedCharacterFunction
  rw [hinst, Fintype.sum_prod_type, hcard, Nat.cast_mul]
  simp_rw [inductionSummand_product]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  field_simp

theorem induced_product_of_character_eq
    (β : OrdinaryIrreducibleCharacter P) (γ : OrdinaryIrreducibleCharacter H)
    (ξ : OrdinaryIrreducibleCharacter (P.prod (⊤ : Subgroup H)))
    (hξ : ∀ x, ξ.character x = β.character ⟨x.val.1, x.property.1⟩ * γ.character x.val.2)
    (g : G) (h : H) :
    inducedCharacterFunction (P.prod (⊤ : Subgroup H)) ξ.character (g, h) =
      inducedCharacterFunction P β.character g * γ.character h := by
  have heq : ξ.character = (productInducingCharacter P β γ).character := by
    funext x
    exact (hξ x).trans (productInducingCharacter_character P β γ x).symm
  rw [heq]
  exact induced_product_character P β γ g h

end Feit.ConductorWidth
