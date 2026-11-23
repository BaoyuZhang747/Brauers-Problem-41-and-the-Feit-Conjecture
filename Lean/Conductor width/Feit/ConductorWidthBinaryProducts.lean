import Feit.ConductorWidthSquareSigns
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! # Binary products of the actual quadratic factors -/

noncomputable section
namespace Feit.ConductorWidthBinaryField

variable {I E : Type*} [Fintype I] [Field E] [Algebra ℚ E]

def product (z : I → E) (b : I → ZMod 2) : E := ∏ i, z i ^ (b i).val

@[simp] theorem product_zero (z : I → E) : product z 0 = 1 := by simp [product]

theorem product_ne_zero (z : I → E) (hz : ∀ i, z i ≠ 0) (b : I → ZMod 2) :
    product z b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i)

theorem product_sq_mem_bot (z : I → E)
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ E)) (b : I → ZMod 2) :
    product z b ^ 2 ∈ (⊥ : IntermediateField ℚ E) := by
  rw [product, ← Finset.prod_pow]
  apply (⊥ : IntermediateField ℚ E).prod_mem
  intro i _
  rw [pow_right_comm]
  exact pow_mem (hsq i) (b i).val

private theorem local_ratio_mem_bot (z : E) (hz : z ≠ 0)
    (hsq : z ^ 2 ∈ (⊥ : IntermediateField ℚ E)) (a b : ZMod 2) :
    z ^ a.val * z ^ b.val / z ^ (a + b).val ∈ (⊥ : IntermediateField ℚ E) := by
  have bit (c : ZMod 2) : c = 0 ∨ c = 1 := by
    have hc := ZMod.val_lt c
    by_cases h : c.val = 0
    · left; exact ZMod.val_injective 2 h
    · right
      apply ZMod.val_injective 2
      change c.val = 1
      omega
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl
  all_goals
    simp only [zero_add, add_zero, show (1 + 1 : ZMod 2) = 0 from rfl,
      ZMod.val_zero, ZMod.val_one, Nat.one_mod, pow_zero, pow_one,
      one_mul, mul_one, div_one, div_self hz]
    first | exact (⊥ : IntermediateField ℚ E).one_mem | simpa only [pow_two] using hsq

/-- Binary multiplication differs from addition of words by a rational,
nonzero scalar; the scalar is the literal quotient displayed here. -/
theorem product_ratio_mem_bot (z : I → E) (hz : ∀ i, z i ≠ 0)
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ E)) (a b : I → ZMod 2) :
    product z a * product z b / product z (a + b) ∈ (⊥ : IntermediateField ℚ E) := by
  simp only [product, Pi.add_apply]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact (⊥ : IntermediateField ℚ E).prod_mem fun i _ =>
    local_ratio_mem_bot (z i) (hz i) (hsq i) (a i) (b i)

theorem product_add_mem_bot_of_div_mem_bot (z : I → E) (hz : ∀ i, z i ≠ 0)
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ E)) (a b : I → ZMod 2)
    (hab : product z a / product z b ∈ (⊥ : IntermediateField ℚ E)) :
    product z (a + b) ∈ (⊥ : IntermediateField ℚ E) := by
  have ha := product_ne_zero z hz a
  have hb := product_ne_zero z hz b
  have habn := product_ne_zero z hz (a + b)
  have hmul : product z a * product z b ∈ (⊥ : IntermediateField ℚ E) := by
    have h := (⊥ : IntermediateField ℚ E).mul_mem hab (product_sq_mem_bot z hsq b)
    have heq : product z a / product z b * product z b ^ 2 = product z a * product z b := by
      field_simp [hb]
    exact heq ▸ h
  have h := (⊥ : IntermediateField ℚ E).div_mem hmul (product_ratio_mem_bot z hz hsq a b)
  have heq : (product z a * product z b) /
      (product z a * product z b / product z (a + b)) = product z (a + b) := by
    field_simp [ha, hb, habn]
  exact heq ▸ h

variable [FiniteDimensional ℚ E] [IsGalois ℚ E]

/-- Rational independence of all products indexed by the given binary code,
when every nonzero word has a genuinely nonrational product. -/
theorem products_linearIndependent (B : Submodule (ZMod 2) (I → ZMod 2))
    (z : I → E) (hz : ∀ i, z i ≠ 0)
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ E))
    (hword : ∀ b : B, b ≠ 0 → product z (b : I → ZMod 2) ∉ (⊥ : IntermediateField ℚ E)) :
    LinearIndependent ℚ (fun b : B => product z (b : I → ZMod 2)) := by
  apply ConductorWidthSquareSigns.linearIndependent_of_ratios_not_rational
    (fun b : B => product z (b : I → ZMod 2))
    (fun b => product_ne_zero z hz _) (fun b => product_sq_mem_bot z hsq _)
  intro a b hab hrat
  have hne : a + b ≠ 0 := by
    intro h
    exact hab ((add_eq_zero_iff_eq_neg.mp h).trans (ZModModule.neg_eq_self b))
  exact hword (a + b) hne (product_add_mem_bot_of_div_mem_bot z hz hsq a b hrat)

end Feit.ConductorWidthBinaryField
