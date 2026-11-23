import Feit.CyclicLineCRTCoordinates
import Feit.CyclotomicPrimePowerLinearImage
import Feit.AffineCocycleOrbits

/-! The actual coefficient cocycle on cyclic complex lines has a range
whose cardinality divides the quotient order 2^a 3^b, when the third roots
belong to the fixed field. The primary linear images and their group
properties are derived from the actual primitive-root action. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicLineAffineOrbits

variable {E : Type*} [CommGroup E] [Finite E] [IsCyclic E]

theorem card_range_dvd (K : IntermediateField ℚ cyclotomicClosure)
    (h3 : ∀ z : cyclotomicClosure, z ^ 3 = 1 → z ∈ K)
    {k l : ℕ} (hcard : Nat.card E = 2 ^ k * 3 ^ l)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (Nat.card E))
    (a : K.fixingSubgroup → (E →* ℂˣ))
    (ha : ∀ σ τ, a (σ * τ) = a σ * LinearCharacterGalois.coefficient σ.val (a τ)) :
    Nat.card (Set.range a) ∣ 2 ^ k * 3 ^ l := by
  let hm : 2 ^ k ∣ Nat.card E := hcard ▸ dvd_mul_right _ _
  let hn : 3 ^ l ∣ Nat.card E := hcard ▸ dvd_mul_left _ _
  let u := CyclotomicPrimePowerLinearImage.primaryAction K hm hζ
  let v := CyclotomicPrimePowerLinearImage.primaryAction K hn hζ
  let φ := (CyclicLineCRTCoordinates.unitAction (2 ^ k)).comp u.range.subtype
  let ψ := (CyclicLineCRTCoordinates.unitAction (3 ^ l)).comp v.range.subtype
  let a₂ := fun σ => CyclicLineCRTCoordinates.component hm (a σ)
  let a₃ := fun σ => CyclicLineCRTCoordinates.component hn (a σ)
  have h₂ : ∀ σ τ, a₂ (σ * τ) = a₂ σ * φ (u.rangeRestrict σ) (a₂ τ) := by
    intro σ τ
    dsimp [a₂]
    rw [ha, map_mul, CyclicLineCRTCoordinates.component_coefficient hm hζ]
    rfl
  have h₃ : ∀ σ τ, a₃ (σ * τ) = a₃ σ * ψ (v.rangeRestrict σ) (a₃ τ) := by
    intro σ τ
    dsimp [a₃]
    rw [ha, map_mul, CyclicLineCRTCoordinates.component_coefficient hn hζ]
    rfl
  have hN : Nat.card (Multiplicative (ZMod (2 ^ k))) = 2 ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hM : Nat.card (Multiplicative (ZMod (3 ^ l))) = 3 ^ l := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hh := AffineCocycleOrbits.card_range_dvd φ u.rangeRestrict a₂ h₂
    ψ v.rangeRestrict a₃ h₃
    (CyclotomicPrimePowerLinearImage.dyadic K hm hζ)
    (CyclotomicPrimePowerLinearImage.ternary K h3 hn hζ) hN hM 1 1
  simp only [map_one, mul_one] at hh
  have hc : (2 ^ k).Coprime (3 ^ l) := (by decide : Nat.Coprime 2 3).pow k l
  let e := CyclicLineCRTCoordinates.coordinates (E := E) hcard hc
  have he : (fun σ => e (a σ)) = fun σ => (a₂ σ, a₃ σ) := by
    funext σ
    apply Prod.ext
    · exact CyclicLineCRTCoordinates.coordinates_fst hcard hc (a σ)
    · exact CyclicLineCRTCoordinates.coordinates_snd hcard hc (a σ)
  have hnat := Nat.card_congr (Equiv.Set.image e (Set.range a) e.injective)
  rw [← Set.range_comp] at hnat
  change Nat.card (Set.range a) = Nat.card (Set.range (fun σ => e (a σ))) at hnat
  rw [he] at hnat
  rw [hnat]
  exact hh

end Feit.CyclicLineAffineOrbits
