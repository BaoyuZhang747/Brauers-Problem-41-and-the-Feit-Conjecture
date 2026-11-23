import Feit.HeckeProjectiveBraidR17
import Feit.CarterGammaAlternatingNormalFormsR17

/-! Two alternating products on the same indexed line satisfy the honest
positive-parameter braid. The common index is derived from the actual
involution product order; the two scalar equations remain intermediate. -/
noncomputable section
namespace Feit.HeckeIndexedAlternatingLinesR18
open CoxeterHeckePresentationR2 CarterGammaAlternatingNormalFormsR17

variable {K H A I : Type*} [Field K] [CharZero K] [Group H]
  [Ring A] [Algebra K A]

theorem alternating_eq (s : I → H) (hs : ∀ i, s i * s i = 1)
    (Q : H → Prop) (B : {w : H // Q w} → A) (t : I → A) (q : I → ℚ)
    (hq : ∀ i, 1 < q i)
    (hquad : ∀ i, t i * t i = ((q i : K) - 1) • t i + (q i : K) • (1 : A))
    (hind : ∀ i, LinearIndependent K ![t i, (1 : A)]) (i j : I) :
    let m := orderOf (s i * s j)
    (∃ hp : Q (word s (CoxeterSystem.alternatingWord i j m)),
      ∃ c : Kˣ, word t (CoxeterSystem.alternatingWord i j m) =
        (c : K) • B ⟨word s (CoxeterSystem.alternatingWord i j m), hp⟩) →
    (∃ hp : Q (word s (CoxeterSystem.alternatingWord j i m)),
      ∃ c : Kˣ, word t (CoxeterSystem.alternatingWord j i m) =
        (c : K) • B ⟨word s (CoxeterSystem.alternatingWord j i m), hp⟩) →
    word t (CoxeterSystem.alternatingWord i j m) =
      word t (CoxeterSystem.alternatingWord j i m) ∧
      (¬Even m → q i = q j) := by
  intro m hleft hright
  obtain ⟨hp₁, c₁, hc₁⟩ := hleft
  obtain ⟨hp₂, c₂, hc₂⟩ := hright
  have hprod : word s (CoxeterSystem.alternatingWord i j m) =
      word s (CoxeterSystem.alternatingWord j i m) :=
    (word_alternating_map s i j m).trans
      ((TwoInvolutionAlternatingCollisionR17.alternating_eq_at_order
        (s i) (s j) (hs i) (hs j)).trans (word_alternating_map s j i m).symm)
  have hindex : (⟨word s (CoxeterSystem.alternatingWord i j m), hp₁⟩ : {w : H // Q w}) =
      ⟨word s (CoxeterSystem.alternatingWord j i m), hp₂⟩ := Subtype.ext hprod
  have hc : ((c₁ * c₂⁻¹ : Kˣ) : K) * (c₂ : K) = (c₁ : K) := by
    change (((c₁ * c₂⁻¹) * c₂ : Kˣ) : K) = (c₁ : K)
    simp only [inv_mul_cancel_right]
  have hline : word t (CoxeterSystem.alternatingWord i j m) =
      ((c₁ * c₂⁻¹ : Kˣ) : K) • word t (CoxeterSystem.alternatingWord j i m) := by
    rw [hc₁, hc₂, smul_smul, hc, hindex]
  exact (HeckeProjectiveBraidR17.alternating_eq_of_scalar
    t q hq hquad hind i j m ((c₁ * c₂⁻¹ : Kˣ) : K) hline).2

end Feit.HeckeIndexedAlternatingLinesR18
