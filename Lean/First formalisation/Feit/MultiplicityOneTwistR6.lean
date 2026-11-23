import Feit.MultiplicityOneSelectionR6
import Feit.InducedRepresentation

/-! Literal coefficient and quotient-line compatibility of the unchanged
isotypic trace used in round08 Lemma 4.14, `hc:multiplicity-one`, lines
280--296. The common-return hypothesis in the first theorem concerns only
the ambient trace; the final manuscript assembly derives it by induction
from the chosen H extension. No selected-trace return is assumed. -/

noncomputable section
namespace Feit.MultiplicityOneTwistR6
open scoped Classical BigOperators
open MultiplicityOneSelectionR6

section Selection
variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup A) [N.Normal] (χ : Irr N)
  (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
  (ρ : Representation ℂ A V)
  (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1)

local instance : Fintype N := Fintype.ofFinite N

/-- Applying coefficients and an inflated quotient line commutes with the
actual multiplicity-one selection, on its literal character values. -/
theorem selected_return (σ : ℂ ≃+* ℂ) (hχ : ∀ n : N, σ (χ n) = χ n)
    (ℓ : A ⧸ N →* ℂˣ)
    (hρ : ∀ a : A, σ (ρ.character a) =
      (ℓ (QuotientGroup.mk' N a) : ℂ) * ρ.character a) (a : A) :
    σ ((selected N χ hinv ρ hmult).character a) =
      (ℓ (QuotientGroup.mk' N a) : ℂ) *
        (selected N χ hinv ρ hmult).character a := by
  rw [selected_formula]
  simp only [map_mul, map_div₀, map_natCast, map_sum, hχ]
  simp_rw [hρ]
  have hn (n : N) : ℓ (QuotientGroup.mk' N (a * n)) = ℓ (QuotientGroup.mk' N a) := by
    have hq : QuotientGroup.mk' N (n : A) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr n.property
    simp only [map_mul, hq, map_one, mul_one]
  simp_rw [hn]
  calc
    _ = χ 1 / (Nat.card N : ℂ) * ((ℓ (QuotientGroup.mk' N a) : ℂ) *
        ∑ n : N, χ n⁻¹ * ρ.character (a * n)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by ring

end Selection

section Induction
variable {A : Type*} [Group A] [Finite A] (H : Subgroup A)

/-- The literal ordinary induction formula commutes with a common
coefficient/linear return on the actual inducing character. -/
theorem induced_return (f : H → ℂ) (σ : ℂ ≃+* ℂ) (η : A →* ℂˣ)
    (hf : ∀ h : H, σ (f h) = (η h : ℂ) * f h) (a : A) :
    σ (inducedCharacterFunction H f a) =
      (η a : ℂ) * inducedCharacterFunction H f a := by
  letI : Fintype A := Fintype.ofFinite A
  have hs (x : A) : σ (inductionSummand H f a x) =
      (η a : ℂ) * inductionSummand H f a x := by
    unfold inductionSummand
    split_ifs with hx
    · rw [hf]
      have he : η (x⁻¹ * a * x) = η a := by
        simp [map_mul, map_inv, mul_comm, mul_left_comm]
      rw [he]
    · simp
  unfold inducedCharacterFunction
  simp only [map_mul, map_inv₀, map_natCast, map_sum, hs]
  rw [← Finset.mul_sum]
  ring

end Induction
end Feit.MultiplicityOneTwistR6
