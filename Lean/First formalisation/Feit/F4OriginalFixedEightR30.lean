import Feit.F4OriginalPrincipalInterfacesR29
import Feit.F4FixedCyclicLowerR29

/-! Choose the manuscript's original order-eight element in the SAME fixed
group once. Its literal cyclic subgroup is pointwise fixed, and the already
constructed lower line uses that subgroup and the pure exceptional generator.
The published input is only existence of the element, not a lower character. -/
noncomputable section
namespace Feit.F4OriginalFixedEightR30
open EndomorphismFixedPeriodR11
open scoped IsMulCommutative

variable {X : Type*} [Group X] (sigma : X →* X) (z : fixed sigma 1)

abbrev lower : Subgroup X := Subgroup.zpowers (z : X)

theorem lower_fixed (l : lower sigma z) : sigma l.val = l.val := by
  have hz : sigma (z : X) = z := by
    simpa only [mem_fixed, Function.iterate_one] using z.property
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp l.property
  rw [← hk, map_zpow, hz]

theorem lower_card (hz : orderOf z = 8) : Nat.card (lower sigma z) = 8 := by
  rw [lower, Nat.card_zpowers, Subgroup.orderOf_coe, hz]

def lowerFinite (hz : orderOf z = 8) : Finite (lower sigma z) :=
  Nat.finite_of_card_ne_zero (by rw [lower_card sigma z hz]; decide)

variable (r : ℕ) (hr : 0 < r) [Finite (fixed sigma r)]
  (horder : orderOf (automorphism sigma r hr) = r)

include horder in
theorem same_original_line (hz : orderOf z = 8) :
    letI := lowerFinite sigma z hz
    ∃ beta0 : lower sigma z →* ℂˣ, Function.Injective beta0 ∧
      characterField (fun l => (beta0 l : ℂ)) = cyclotomicField 8 ∧
      ∃ Y : CyclicNormCarrier.carrier
          (F4FixedCyclicLowerR29.lower sigma r hr (lower sigma z) (lower_fixed sigma z))
          (F4FixedCyclicLowerR29.element sigma r hr (lower sigma z) (lower_fixed sigma z)) →* ℂˣ,
        (∀ l : lower sigma z, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
          (F4FixedCyclicLowerR29.lower sigma r hr (lower sigma z) (lower_fixed sigma z))
          (F4FixedCyclicLowerR29.element sigma r hr (lower sigma z) (lower_fixed sigma z)))
            (F4FixedCyclicLowerR29.lowerEquiv sigma r hr (lower sigma z) (lower_fixed sigma z) l)) =
              beta0 l) ∧
        (Y (CyclicNormCarrier.generator
          (F4FixedCyclicLowerR29.lower sigma r hr (lower sigma z) (lower_fixed sigma z))
          (F4FixedCyclicLowerR29.element sigma r hr (lower sigma z) (lower_fixed sigma z))) : ℂ) = 1 ∧
        ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
          (∀ c : cyclotomicClosure, (c : ℂ) ∈ cyclotomicField 8 → tau c = c) →
            LinearCharacterGalois.coefficient tau Y = Y := by
  letI := lowerFinite sigma z hz
  exact F4FixedCyclicLowerR29.exists_fixed_line sigma r hr (lower sigma z)
    (lower_fixed sigma z) (lower_card sigma z hz) horder

end Feit.F4OriginalFixedEightR30
