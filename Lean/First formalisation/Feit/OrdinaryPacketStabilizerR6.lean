import Feit.IrrGaloisActions

/-! The literal setwise coefficient stabilizer of a set of actual irreducible
characters. Its subgroup laws follow from the proved coefficient-action laws.
This construction does not replace a packet by an individual constituent or
assert that their fields coincide. The lower-group Brauer realization input
only supplies the existing actual coefficient permutation. -/

noncomputable section
namespace Feit.OrdinaryPacketStabilizerR6

variable {G : Type*} [Group G] [Finite G]
  (hG : BrauerRealisationInput G) (P : Set (Irr G))

def packetStabilizer : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) where
  carrier := {σ | Irr.galoisConjugate hG σ '' P = P}
  one_mem' := by simp only [Set.mem_ofPred_eq, Irr.galoisConjugate_one, Set.image_id']
  mul_mem' := by
    intro σ τ hσ hτ
    change Irr.galoisConjugate hG (σ * τ) '' P = P
    simp_rw [Irr.galoisConjugate_mul]
    rw [← Set.image_image, hτ, hσ]
  inv_mem' := by
    intro σ hσ
    change Irr.galoisConjugate hG σ⁻¹ '' P = P
    have he := congrArg (Set.image (Irr.galoisConjugate hG σ⁻¹)) hσ
    rw [Set.image_image] at he
    simpa only [← Irr.galoisConjugate_mul, inv_mul_cancel,
      Irr.galoisConjugate_one, Set.image_id'] using he.symm

@[simp] theorem mem_packetStabilizer (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    σ ∈ packetStabilizer hG P ↔ Irr.galoisConjugate hG σ '' P = P := Iff.rfl

/-- The field fixed by the setwise stabilizer, as a literal complex subfield. -/
def packetFixedField : IntermediateField ℚ ℂ :=
  (IntermediateField.fixedField (packetStabilizer hG P)).map cyclotomicClosure.val

end Feit.OrdinaryPacketStabilizerR6
