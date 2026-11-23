import Feit.CyclicLineCoordinates
import Feit.AffineCocycleOrbits
import Feit.PrimePowerUnitGroups

/-! Actual coefficient-affine orbits on the dual of a finite abelian
2-group. The quotient need not be cyclic: its full complex linear-character
group has the same cardinality, and the literal coefficient image is a
2-group because it acts by the primitive-root scalar exponents. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.AbelianTwoLineOrbits

variable {E : Type*} [CommGroup E] [Finite E]

def dualEquiv : (E →* ℂˣ) ≃* E := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent E) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  exact (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity E ℂ).some

theorem dual_finite : Finite (E →* ℂˣ) :=
  Finite.of_injective (dualEquiv (E := E)) dualEquiv.injective

theorem dual_card : Nat.card (E →* ℂˣ) = Nat.card E :=
  Nat.card_congr (dualEquiv (E := E)).toEquiv

variable {Γ : Type*} [Group Γ]
    (ι : Γ →* (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))

/-- The entire actual coefficient image is a 2-group, without requiring
the coefficient automorphisms to fix any nontrivial roots. -/
theorem coefficient_image_isPGroup {a : ℕ} (hcard : Nat.card E = 2 ^ a) :
    IsPGroup 2 (LinearCharacterGalois.coefficientAction (G := E) |>.comp ι).range := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ cyclotomicClosure
    (Set.mem_univ (Nat.card E)) (Nat.card_pos.ne')
  have hu : IsPGroup 2 (ZMod (Nat.card E))ˣ := by
    rw [hcard]
    exact PrimePowerUnitGroups.dyadic a
  intro g
  obtain ⟨σ, hσ⟩ := g.property
  obtain ⟨b, hb⟩ := hu (hζ.autToPow ℚ (ι σ))
  refine ⟨b, Subtype.ext ?_⟩
  change g.val ^ (2 ^ b) = 1
  rw [← hσ, ← map_pow]
  apply MulEquiv.ext
  intro ℓ
  change LinearCharacterGalois.coefficient (ι (σ ^ (2 ^ b))) ℓ = ℓ
  rw [map_pow, CyclicLineCoordinates.coefficient_eq_pow hζ, map_pow, hb]
  have hm : Nat.ModEq (Nat.card E) (1 : ZMod (Nat.card E)).val 1 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp
  have hp : ℓ ^ Nat.card E = 1 := by
    ext x
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one',
      map_one]
  exact (pow_eq_pow_of_modEq hm hp).trans (pow_one ℓ)

/-- A genuine coefficient cocycle has range cardinality dividing the
cardinality of the whole abelian 2-group dual. -/
theorem card_range_dvd {a : ℕ} (hcard : Nat.card E = 2 ^ a)
    (c : Γ → (E →* ℂˣ))
    (hc : ∀ σ τ, c (σ * τ) = c σ * LinearCharacterGalois.coefficient (ι σ) (c τ)) :
    Nat.card (Set.range c) ∣ Nat.card E := by
  let : Finite (E →* ℂˣ) := dual_finite
  let f := (LinearCharacterGalois.coefficientAction (G := E)).comp ι
  let φ := f.range.subtype
  let u := f.rangeRestrict
  have hc' : ∀ σ τ, c (σ * τ) = c σ * φ (u σ) (c τ) := hc
  let F := AffineCocycleOrbits.hom φ u c hc'
  let : MulAction ((E →* ℂˣ) ⋊[φ] f.range) (E →* ℂˣ) :=
    SemidirectAffineOrbits.action (N := E →* ℂˣ) (G := f.range) φ
  have hp : IsPGroup 2 ((E →* ℂˣ) ⋊[φ] f.range) :=
    SemidirectAffineOrbits.isPGroup φ
      (IsPGroup.of_card (dual_card.trans hcard)) (coefficient_image_isPGroup ι hcard)
  have he : Set.range c = MulAction.orbit F.range (1 : E →* ℂˣ) := by
    ext ℓ
    constructor
    · rintro ⟨σ, rfl⟩
      apply MulAction.mem_orbit_iff.mpr
      refine ⟨F.rangeRestrict σ, ?_⟩
      change c σ * φ (u σ) 1 = c σ
      rw [map_one]
      exact mul_one (c σ)
    · intro hℓ
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hℓ
      obtain ⟨σ, hσ⟩ := g.property
      refine ⟨σ, ?_⟩
      change g.val.left * φ g.val.right 1 = ℓ at hg
      rw [← hσ] at hg
      change c σ * φ (u σ) 1 = ℓ at hg
      rw [map_one] at hg
      exact (mul_one (c σ)).symm.trans hg
  rw [he, hcard]
  exact PGroupOrbitDivisibility.card_orbit_dvd (hp.to_subgroup F.range)
    (dual_card.trans hcard) 1

end Feit.AbelianTwoLineOrbits
