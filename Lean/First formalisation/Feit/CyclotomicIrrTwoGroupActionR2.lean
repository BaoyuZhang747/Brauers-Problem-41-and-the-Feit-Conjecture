import Feit.IrrGaloisActions
import Feit.PrimePowerUnitGroups

/-!
# The actual coefficient permutation group of a finite two-group

The image of all rational automorphisms of the concrete cyclotomic closure
on actual irreducible characters is a two-group. This follows from the
already proved group-order cyclotomic value bound and the actual exponent
action on one primitive root. The ordinary Brauer realization input is
explicit; no fixed constituent or rationality conclusion is assumed.
-/

noncomputable section
namespace Feit.CyclotomicIrrTwoGroupActionR2

variable {G : Type} [Group G] [Finite G]

def coefficientAction (h : BrauerRealisationInput G) :
    (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) →* Equiv.Perm (Irr G) where
  toFun := Irr.galoisEquiv h
  map_one' := by apply Equiv.ext; intro χ; exact Irr.galoisConjugate_one h χ
  map_mul' σ τ := by apply Equiv.ext; intro χ; exact Irr.galoisConjugate_mul h σ τ χ

theorem closureValue_mem_adjoin (χ : Irr G) {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ (Nat.card G)) (g : G) :
    χ.closureValue g ∈ IntermediateField.adjoin ℚ {ζ} := by
  let F := IntermediateField.adjoin ℚ ({ζ} : Set cyclotomicClosure)
  have hF : cyclotomicField (Nat.card G) ≤ F.map cyclotomicClosure.val := by
    rw [cyclotomicField_eq_adjoin_primitiveRoot Nat.card_pos
      (hζ.map_of_injective (f := cyclotomicClosure.val) Subtype.val_injective)]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (rfl : x = (ζ : ℂ))
    exact (IntermediateField.mem_map F).mpr
      ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ), rfl⟩
  have hc : (χ.closureValue g : ℂ) ∈ cyclotomicField (Nat.card G) := by
    rw [Irr.closureValue_coe]
    apply χ.realization.field_le_cyclotomic_card
    rw [χ.realization_field]
    exact mem_characterField χ g
  obtain ⟨x, hx, heq⟩ := (IntermediateField.mem_map F).mp (hF hc)
  have he : x = χ.closureValue g := Subtype.val_injective heq
  simpa only [he] using hx

theorem conjugate_eq_self_of_root_fixed (h : BrauerRealisationInput G)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (hσ : σ ζ = ζ) (χ : Irr G) :
    Irr.galoisConjugate h σ χ = χ := by
  have hf : ∀ x ∈ IntermediateField.adjoin ℚ ({ζ} : Set cyclotomicClosure), σ x = x := by
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ σ).mpr
    rintro x (rfl : x = ζ)
    exact hσ
  ext g
  rw [Irr.galoisConjugate_apply, hf _ (closureValue_mem_adjoin χ hζ g), Irr.closureValue_coe]

theorem coefficient_image_isPGroup (h : BrauerRealisationInput G) (hG : IsPGroup 2 G) :
    IsPGroup 2 (coefficientAction h).range := by
  obtain ⟨a, ha⟩ := hG.exists_card_eq
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ cyclotomicClosure
    (Set.mem_univ (Nat.card G)) (Nat.card_pos.ne')
  have hu : IsPGroup 2 (ZMod (Nat.card G))ˣ := by
    rw [ha]
    exact PrimePowerUnitGroups.dyadic a
  intro x
  obtain ⟨σ, hσ⟩ := x.property
  obtain ⟨b, hb⟩ := hu (hζ.autToPow ℚ σ)
  refine ⟨b, Subtype.ext ?_⟩
  change x.val ^ (2 ^ b) = 1
  rw [← hσ, ← map_pow]
  apply Equiv.ext
  intro χ
  change Irr.galoisConjugate h (σ ^ (2 ^ b)) χ = χ
  apply conjugate_eq_self_of_root_fixed h hζ
  have hp : hζ.autToPow ℚ (σ ^ (2 ^ b)) = 1 := by rw [map_pow, hb]
  have hs := (hζ.autToPow_spec ℚ (σ ^ (2 ^ b))).symm
  rw [hp] at hs
  have hm : Nat.ModEq (Nat.card G) (1 : ZMod (Nat.card G)).val 1 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp
  exact hs.trans ((pow_eq_pow_of_modEq hm hζ.pow_eq_one).trans (pow_one ζ))

end Feit.CyclotomicIrrTwoGroupActionR2
