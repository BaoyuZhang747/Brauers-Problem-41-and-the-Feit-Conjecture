import Feit.CyclotomicComplexAutomorphismR25

/-! Compatibility with the prescribed cyclotomic action on actual character
values. The extension law is supplied by the preceding existence theorem;
it is not an additional manuscript hypothesis. The same gamma may be used
for all groups and characters below. -/
noncomputable section
namespace Feit.CyclotomicComplexCharacterCompatibilityR25

variable (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (gamma : ℂ ≃+* ℂ)
  (hgamma : ∀ z : cyclotomicClosure, gamma (z : ℂ) = (sigma z : ℂ))

include hgamma

theorem character_value {G : Type*} [Group G] [Finite G]
    (chi : Irr G) (g : G) :
    gamma (chi g) = (sigma (chi.closureValue g) : ℂ) := by
  rw [← Irr.closureValue_coe chi g]
  exact hgamma (chi.closureValue g)

theorem galois_value {G : Type*} [Group G] [Finite G]
    (hG : BrauerRealisationInput G) (chi : Irr G) (g : G) :
    gamma (chi g) = Irr.galoisConjugate hG sigma chi g := by
  rw [Irr.galoisConjugate_apply]
  exact character_value sigma gamma hgamma chi g

theorem fixes_character {G : Type*} [Group G] [Finite G]
    (chi : Irr G) (hfix : FixesFieldInCyclotomicClosure chi.field sigma) :
    ∀ g, gamma (chi g) = chi g := by
  intro g
  rw [character_value sigma gamma hgamma chi g,
    (Irr.fixes_field_iff_fixes_closureValue chi sigma).mp hfix g,
    Irr.closureValue_coe]

theorem galois_twist_iff {G : Type*} [Group G] [Finite G]
    (hG : BrauerRealisationInput G) (chi : Irr G) (a : G →* ℂˣ) :
    Irr.galoisConjugate hG sigma chi = chi.twist a ↔
      ∀ g, gamma (chi g) = (a g : ℂ) * chi g := by
  constructor
  · intro h g
    rw [galois_value sigma gamma hgamma hG chi g, h, Irr.twist_apply]
  · intro h
    apply Irr.ext
    intro g
    rw [← galois_value sigma gamma hgamma hG chi g, Irr.twist_apply]
    exact h g

end Feit.CyclotomicComplexCharacterCompatibilityR25
