import Feit.Induction
import Feit.CyclotomicClosure
import Mathlib.GroupTheory.Index

/-!
# Coefficient actions and normalized ordinary induction

All identities here follow from the literal finite-sum induction formula.
They apply over the concrete cyclotomic closure and agree with the existing
complex formula. In particular, coefficient automorphisms commute with
induction, and normalized inducing functions with a common degree index give
equal normalized induced values.

These are scalar-function steps used in the final paragraph of
`red:normal-base`. This module does not assert Mackey's restriction formula,
Clifford irreducibility, or the normal-base correspondence.
-/

noncomputable section

namespace Feit

open scoped BigOperators

universe u v w

section GenericFormula

variable {G : Type u} [Group G]
variable {F : Type v} [Field F]

/-- The actual ordinary induction summand over an arbitrary coefficient field. -/
def inductionSummandOver (H : Subgroup G) (ψ : H → F) (g x : G) : F := by
  classical
  exact if hx : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, hx⟩ else 0

/-- The literal ordinary induction formula over a coefficient field. -/
def inducedCharacterFunctionOver [Finite G] (H : Subgroup G) (ψ : H → F) : G → F := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  exact fun g => (Nat.card H : F)⁻¹ * ∑ x : G, inductionSummandOver H ψ g x

theorem inductionSummandOver_mul (H : Subgroup G) (ψ : H → F)
    (a : F) (g x : G) :
    inductionSummandOver H (fun h => a * ψ h) g x = a * inductionSummandOver H ψ g x := by
  classical
  unfold inductionSummandOver
  split_ifs <;> simp

theorem map_inductionSummandOver {E : Type w} [Field E]
    (σ : F →+* E) (H : Subgroup G) (ψ : H → F) (g x : G) :
    σ (inductionSummandOver H ψ g x) =
      inductionSummandOver H (fun h => σ (ψ h)) g x := by
  classical
  unfold inductionSummandOver
  split_ifs <;> simp

variable [Finite G]

/-- Induction commutes with every coefficient-field homomorphism. -/
theorem map_inducedCharacterFunctionOver {E : Type w} [Field E]
    (σ : F →+* E) (H : Subgroup G) (ψ : H → F) (g : G) :
    σ (inducedCharacterFunctionOver H ψ g) =
      inducedCharacterFunctionOver H (fun h => σ (ψ h)) g := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  unfold inducedCharacterFunctionOver
  simp only [map_mul, map_inv₀, map_natCast, map_sum, map_inductionSummandOver]

/-- Scalar multiplication of the inducing function commutes with induction. -/
theorem inducedCharacterFunctionOver_mul (H : Subgroup G) (ψ : H → F)
    (a : F) (g : G) :
    inducedCharacterFunctionOver H (fun h => a * ψ h) g =
      a * inducedCharacterFunctionOver H ψ g := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  unfold inducedCharacterFunctionOver
  simp_rw [inductionSummandOver_mul]
  rw [← Finset.mul_sum]
  ac_rfl

/-- Division by a scalar also commutes with the literal induction formula. -/
theorem inducedCharacterFunctionOver_div (H : Subgroup G) (ψ : H → F)
    (a : F) (g : G) :
    inducedCharacterFunctionOver H (fun h => ψ h / a) g =
      inducedCharacterFunctionOver H ψ g / a := by
  simpa only [div_eq_mul_inv, mul_comm] using
    inducedCharacterFunctionOver_mul H ψ a⁻¹ g

/-- The value at the identity is the usual group-order ratio times the
inducing value at the identity, directly from the finite sum. -/
theorem inducedCharacterFunctionOver_one (H : Subgroup G) (ψ : H → F) :
    inducedCharacterFunctionOver H ψ 1 =
      ((Nat.card G : F) / (Nat.card H : F)) * ψ 1 := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hs (x : G) : inductionSummandOver H ψ 1 x = ψ 1 := by
    simp only [inductionSummandOver, mul_one, inv_mul_cancel, dif_pos H.one_mem]
    exact congrArg ψ (Subtype.ext rfl)
  unfold inducedCharacterFunctionOver
  simp_rw [hs]
  simp [Nat.card_eq_fintype_card,
    div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- In characteristic zero the degree multiplier is the actual subgroup index. -/
theorem inducedCharacterFunctionOver_one_eq_index_mul [CharZero F]
    (H : Subgroup G) (ψ : H → F) :
    inducedCharacterFunctionOver H ψ 1 = (H.index : F) * ψ 1 := by
  rw [inducedCharacterFunctionOver_one, ← H.index_mul_card, Nat.cast_mul]
  have hH : (Nat.card H : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  rw [mul_div_cancel_right₀ _ hH]

/-- A common degree index preserves equality of normalized inducing values.
The two inducing degrees may differ and no irreducibility premise is used. -/
theorem normalized_induced_eq_of_normalized_values
    (H : Subgroup G) (ψ φ : H → F) (d e k : F)
    (hnormalized : ∀ h, ψ h / d = φ h / e) (g : G) :
    inducedCharacterFunctionOver H ψ g / (k * d) =
      inducedCharacterFunctionOver H φ g / (k * e) := by
  have hI : inducedCharacterFunctionOver H ψ g / d =
      inducedCharacterFunctionOver H φ g / e := by
    rw [← inducedCharacterFunctionOver_div, ← inducedCharacterFunctionOver_div]
    have hfun : (fun h => ψ h / d) = (fun h => φ h / e) := funext hnormalized
    rw [hfun]
  calc
    _ = (inducedCharacterFunctionOver H ψ g / d) / k := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    _ = (inducedCharacterFunctionOver H φ g / e) / k := congrArg (fun x => x / k) hI
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl

/-- Normalizing by the actual induced degrees gives the same induced function
whenever the inducing functions have the same normalized values. -/
theorem normalized_induced_eq [CharZero F]
    (H : Subgroup G) (ψ φ : H → F)
    (hnormalized : ∀ h, ψ h / ψ 1 = φ h / φ 1) (g : G) :
    inducedCharacterFunctionOver H ψ g / inducedCharacterFunctionOver H ψ 1 =
      inducedCharacterFunctionOver H φ g / inducedCharacterFunctionOver H φ 1 := by
  rw [inducedCharacterFunctionOver_one_eq_index_mul,
    inducedCharacterFunctionOver_one_eq_index_mul]
  exact normalized_induced_eq_of_normalized_values H ψ φ (ψ 1) (φ 1)
    (H.index : F) hnormalized g

/-- The scalar last step for restrictions already expressed by literal
induction formulas. The equal natural-number indices and the two degree
identities are explicit. Establishing these restriction formulas by Mackey's
theorem is a separate task, not a conclusion or an asserted fact here. -/
theorem normalized_restrictions_eq_of_induction_formulas
    (H : Subgroup G) (Ξ Ψ : G → F) (ξ β : H → F)
    (d e i j upperDegree lowerDegree : ℕ)
    (hindex : i = j) (hupperDegree : upperDegree = i * d)
    (hlowerDegree : lowerDegree = j * e)
    (hupper : Ξ = inducedCharacterFunctionOver H ξ)
    (hlower : Ψ = inducedCharacterFunctionOver H β)
    (hnormalized : ∀ h, ξ h / (d : F) = β h / (e : F)) (g : G) :
    Ξ g / (upperDegree : F) = Ψ g / (lowerDegree : F) := by
  rw [hupper, hlower, hupperDegree, hlowerDegree, hindex, Nat.cast_mul, Nat.cast_mul]
  exact normalized_induced_eq_of_normalized_values H ξ β (d : F) (e : F)
    (j : F) hnormalized g

end GenericFormula

section ComplexAndClosure

variable {G : Type u} [Group G] [Finite G]

/-- Agreement with the complex induction function already used for primitive characters. -/
theorem inducedCharacterFunctionOver_complex_eq (H : Subgroup G) (ψ : H → ℂ) :
    inducedCharacterFunctionOver H ψ = inducedCharacterFunction H ψ := rfl

theorem inducedCharacterFunction_coefficient_conjugate
    (H : Subgroup G) (ψ : H → ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) (g : G) :
    σ (inducedCharacterFunction H ψ g) =
      inducedCharacterFunction H (fun h => σ (ψ h)) g :=
  map_inducedCharacterFunctionOver σ.toRingHom H ψ g

/-- The same coefficient identity holds over the concrete cyclotomic closure. -/
theorem cyclotomic_inducedCharacterFunction_coefficient_conjugate
    (H : Subgroup G) (ψ : H → cyclotomicClosure)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : G) :
    σ (inducedCharacterFunctionOver H ψ g) =
      inducedCharacterFunctionOver H (fun h => σ (ψ h)) g :=
  map_inducedCharacterFunctionOver σ.toRingHom H ψ g

/-- Pointwise fixedness of an inducing function implies fixedness after
induction. No converse, which would require inertia/Clifford information, is asserted. -/
theorem cyclotomic_induced_fixed_of_fixed
    (H : Subgroup G) (ψ : H → cyclotomicClosure)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hψ : ∀ h, σ (ψ h) = ψ h) (g : G) :
    σ (inducedCharacterFunctionOver H ψ g) = inducedCharacterFunctionOver H ψ g := by
  rw [cyclotomic_inducedCharacterFunction_coefficient_conjugate]
  have hf : (fun h => σ (ψ h)) = ψ := funext hψ
  rw [hf]

/-- Coercing the closure-valued induction formula gives exactly complex induction. -/
theorem cyclotomic_inducedCharacterFunction_coe
    (H : Subgroup G) (ψ : H → cyclotomicClosure) (g : G) :
    ((inducedCharacterFunctionOver H ψ g : cyclotomicClosure) : ℂ) =
      inducedCharacterFunction H (fun h => (ψ h : ℂ)) g :=
  map_inducedCharacterFunctionOver cyclotomicClosure.val.toRingHom H ψ g

/-- The ordinary-character specialization uses actual traces and their degrees. -/
theorem normalized_induced_ordinary_eq
    (H : Subgroup G) (ψ φ : OrdinaryIrreducibleCharacter H)
    (hnormalized : ∀ h, ψ.character h / (ψ.degree : ℂ) =
      φ.character h / (φ.degree : ℂ)) (g : G) :
    inducedCharacterFunction H ψ.character g /
        inducedCharacterFunction H ψ.character 1 =
      inducedCharacterFunction H φ.character g /
        inducedCharacterFunction H φ.character 1 := by
  apply normalized_induced_eq H ψ.character φ.character
  simpa only [OrdinaryIrreducibleCharacter.character_one] using hnormalized

/-- If two actual ordinary characters are given by these literal induction
formulas, the normalized equality applies to their actual trace degrees. -/
theorem OrdinaryIrreducibleCharacter.normalized_eq_of_induced
    (Ξ Ψ : OrdinaryIrreducibleCharacter G) (H : Subgroup G)
    (ξ β : OrdinaryIrreducibleCharacter H)
    (hΞ : Ξ.character = inducedCharacterFunction H ξ.character)
    (hΨ : Ψ.character = inducedCharacterFunction H β.character)
    (hnormalized : ∀ h, ξ.character h / (ξ.degree : ℂ) =
      β.character h / (β.degree : ℂ)) (g : G) :
    Ξ.character g / (Ξ.degree : ℂ) = Ψ.character g / (Ψ.degree : ℂ) := by
  rw [← Ξ.character_one, ← Ψ.character_one, hΞ, hΨ]
  exact normalized_induced_ordinary_eq H ξ β hnormalized g

end ComplexAndClosure

end Feit
