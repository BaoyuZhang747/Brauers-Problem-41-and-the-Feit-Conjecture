import Feit.AbelianTwoExtensionDegree
import Feit.AbelianTwoConductorBound

/-! The field/conductor bound for the same prescribed ordinary extension
across an actual abelian 2-group quotient. The degree is derived from its
coefficient orbit. Only the basic-set detector's actual outside-prime
unramifiedness remains an input; no degree or conductor bound is supplied. -/

noncomputable section
namespace Feit.AbelianTwoExtensionConductor
open NumberField
open scoped IsMulCommutative

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    [IsMulCommutative (A ⧸ N)] (θ : Irr N) (X : CharacterExtensions N θ)

theorem field_and_conductor (hrational : θ.field = ⊥)
    (hA : BrauerRealisationInput A) (hQ : IsPGroup 2 (A ⧸ N))
    {r : ℕ} (hr : 0 < r)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1) :
    X.val.field ≤ cyclotomicField (4 * Nat.card (A ⧸ N) * r) ∧
      X.val.conductor ∣ 4 * Nat.card (A ⧸ N) * r := by
  have hC : HasCyclotomicConductor X.val.field := by
    rw [← X.val.realization_field]
    exact X.val.realization.hasCyclotomicConductor
  have hd := AbelianTwoExtensionDegree.finrank_dvd_of_rational N θ X hrational hA hQ
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQ
  rw [ha] at hd ⊢
  exact ⟨AbelianTwoConductorBound.field_le X.val.field hC hr hd he,
    AbelianTwoConductorBound.conductor_dvd X.val.field hC hr hd he⟩

end Feit.AbelianTwoExtensionConductor
