import Feit.LinearCharacters
import Feit.TensorCharacterFields
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Prescribed primitive values on actual cyclic factors of a norm carrier.
This proves the value-field calculation in e7_carriers.tex, independently
of the still separate Lie-group embedding and centralizer assertions. -/

noncomputable section
namespace Feit.CyclicCarrierValueField

variable {G H Z M : Type*} [Group G] [Group H] [Group Z] [Group M]

def cyclicLine (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {n : ℕ} (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) n) (horder : orderOf g = n) :
    G →* ℂˣ :=
  monoidHomOfForallMemZpowers hg (by
    have hz : orderOf ζ = n := orderOf_units.symm.trans hζ.eq_orderOf.symm
    exact (hz.trans horder.symm).dvd)

@[simp] theorem cyclicLine_generator (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {n : ℕ} (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) n) (horder : orderOf g = n) :
    cyclicLine g hg ζ hζ horder g = ζ :=
  monoidHomOfForallMemZpowers_apply_gen _ _

theorem cyclicLine_field (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {n : ℕ} (hn : 0 < n) (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) n)
    (horder : orderOf g = n) :
    characterField (fun x => (cyclicLine g hg ζ hζ horder x : ℂ)) = cyclotomicField n := by
  rw [cyclotomicField_eq_adjoin_primitiveRoot hn hζ]
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro x
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    simp only [map_zpow, cyclicLine_generator, Units.val_zpow_eq_zpow_val]
    exact (IntermediateField.adjoin ℚ {(ζ : ℂ)}).toSubfield.zpow_mem
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) j
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    simpa using mem_characterField
      (fun x => (cyclicLine g hg ζ hζ horder x : ℂ)) g

theorem coprod_field (χ : G →* ℂˣ) (ψ : H →* ℂˣ) :
    characterField (fun x => (χ.coprod ψ x : ℂ)) =
      characterField (fun g => (χ g : ℂ)) ⊔ characterField (fun h => (ψ h : ℂ)) := by
  have hχ : (OrdinaryIrreducibleCharacter.ofLinearCharacter χ).character =
      fun g => (χ g : ℂ) := funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character χ)
  have hψ : (OrdinaryIrreducibleCharacter.ofLinearCharacter ψ).character =
      fun h => (ψ h : ℂ) := funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character ψ)
  simpa only [OrdinaryIrreducibleCharacter.field, hχ, hψ,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    MonoidHom.coprod_apply, Units.val_mul] using
    characterField_external_product
      (OrdinaryIrreducibleCharacter.ofLinearCharacter χ)
      (OrdinaryIrreducibleCharacter.ofLinearCharacter ψ)

def productLine (ε : Z →* ℂˣ) (χ : G →* ℂˣ) (ψ : H →* ℂˣ) :
    Z × (G × H) →* ℂˣ := ε.coprod (χ.coprod ψ)

@[simp] theorem productLine_scalar (ε : Z →* ℂˣ) (χ : G →* ℂˣ)
    (ψ : H →* ℂˣ) (z : Z) : productLine ε χ ψ (z, 1) = ε z := by
  simp [productLine]

@[simp] theorem productLine_left (ε : Z →* ℂˣ) (χ : G →* ℂˣ)
    (ψ : H →* ℂˣ) (g : G) : productLine ε χ ψ (1, g, 1) = χ g := by
  simp [productLine]

@[simp] theorem productLine_right (ε : Z →* ℂˣ) (χ : G →* ℂˣ)
    (ψ : H →* ℂˣ) (h : H) : productLine ε χ ψ (1, 1, h) = ψ h := by
  simp [productLine]

theorem productLine_field (ε : Z →* ℂˣ) (χ : G →* ℂˣ) (ψ : H →* ℂˣ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hχ : characterField (fun g => (χ g : ℂ)) = cyclotomicField m)
    (hψ : characterField (fun h => (ψ h : ℂ)) = cyclotomicField n)
    (hε : ∀ z, (ε z : ℂ) = 1 ∨ (ε z : ℂ) = -1) :
    characterField (fun x => (productLine ε χ ψ x : ℂ)) =
      cyclotomicField (Nat.lcm m n) := by
  rw [productLine, coprod_field, coprod_field, hχ, hψ, cyclotomicField_sup hm hn]
  apply sup_eq_right.mpr
  apply characterField_le_iff.mpr
  intro z
  rcases hε z with hz | hz
  · rw [hz]; exact one_mem _
  · rw [hz]; exact neg_mem (one_mem _)

/-- The prescribed central scalar and two primitive values give the exact
cyclotomic field. No field equality is a premise of this construction. -/
theorem exists_product_line (ε : Z →* ℂˣ)
    (hε : ∀ z, (ε z : ℂ) = 1 ∨ (ε z : ℂ) = -1)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (h : H) (hh : ∀ x, x ∈ Subgroup.zpowers h)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcoprime : m.Coprime n)
    (ζ : ℂˣ) (η : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) m)
    (hη : IsPrimitiveRoot (η : ℂ) n) (hgorder : orderOf g = m) (hhorder : orderOf h = n) :
    ∃ β : Z × (G × H) →* ℂˣ,
      (∀ z, β (z, 1) = ε z) ∧ β (1, g, 1) = ζ ∧ β (1, 1, h) = η ∧
      characterField (fun x => (β x : ℂ)) = cyclotomicField (m * n) := by
  let χ := cyclicLine g hg ζ hζ hgorder
  let ψ := cyclicLine h hh η hη hhorder
  refine ⟨productLine ε χ ψ, productLine_scalar ε χ ψ, ?_, ?_, ?_⟩
  · simp [χ]
  · simp [ψ]
  · rw [productLine_field ε χ ψ hm hn
      (cyclicLine_field g hg hm ζ hζ hgorder)
      (cyclicLine_field h hh hn η hη hhorder) hε, hcoprime.lcm_eq_mul]

/-- Transport through the actual group identification preserves all values
and the exact generated field. -/
def transport (e : Z × (G × H) ≃* M) (β : Z × (G × H) →* ℂˣ) : M →* ℂˣ :=
  β.comp e.symm.toMonoidHom

@[simp] theorem transport_apply (e : Z × (G × H) ≃* M)
    (β : Z × (G × H) →* ℂˣ) (x : Z × (G × H)) : transport e β (e x) = β x := by
  simp [transport]

theorem transport_field (e : Z × (G × H) ≃* M) (β : Z × (G × H) →* ℂˣ) :
    characterField (fun x => (transport e β x : ℂ)) = characterField (fun x => (β x : ℂ)) :=
  characterField_comp_eq_of_surjective (fun x => (β x : ℂ)) e.symm e.symm.surjective

theorem sign_of_exponent_two (ε : Z →* ℂˣ) (hZ : ∀ z : Z, z ^ 2 = 1) (z : Z) :
    (ε z : ℂ) = 1 ∨ (ε z : ℂ) = -1 := by
  have hz : (ε z : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) (congrArg ε (hZ z))
    simpa using h
  exact sq_eq_one_iff.mp hz

end Feit.CyclicCarrierValueField
