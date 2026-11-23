import Feit.OrdinaryPacketStabilizerR6
import Feit.OrdinaryCliffordOrbitR3
import Feit.ExtensionReturnFieldDegree
import Mathlib.FieldTheory.Galois.Infinite

/-! The field fixed by a normal restriction packet lies in every constituent
field. Clifford conjugacy and commutation of coefficient and domain actions
prove that an automorphism fixing one constituent fixes the whole packet
pointwise. Infinite Galois correspondence then gives the actual field
inclusion. No packet-fixing or desired field inclusion is an input, and no
cyclic quotient assumption is needed. The existing lower-group Brauer
realization input defines its actual coefficient permutation. -/

noncomputable section
namespace Feit.OrdinaryNormalPacketFieldR6
open OrdinaryPacketStabilizerR6 ExtensionReturnFieldDegree

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (hN : BrauerRealisationInput N)
  (χ : Irr G) (θ : Irr N) (hθ : Irr.LiesAbove N.subtype θ χ)

include hθ in
theorem coefficient_fixes_constituents
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : Irr.galoisConjugate hN σ θ = θ)
    (ψ : Irr N) (hψ : Irr.LiesAbove N.subtype ψ χ) :
    Irr.galoisConjugate hN σ ψ = ψ := by
  obtain ⟨g, rfl⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N χ θ ψ hθ hψ
  change Irr.galoisConjugate hN σ
      (Irr.domainConjugate (MulAut.conjNormal g).symm θ) =
    Irr.domainConjugate (MulAut.conjNormal g).symm θ
  rw [Irr.galoisConjugate_domainConjugate, hfix]

include hθ in
theorem packetFixedField_le_constituent_field :
    packetFixedField hN {ψ : Irr N | Irr.LiesAbove N.subtype ψ χ} ≤ θ.field := by
  have hle : (characterFieldInClosure θ).fixingSubgroup ≤
      packetStabilizer hN {ψ : Irr N | Irr.LiesAbove N.subtype ψ χ} := by
    intro σ hσ
    have hfix : Irr.galoisConjugate hN σ θ = θ :=
      (Irr.galoisConjugate_eq_self_iff hN σ θ).mpr
        ((mem_characterFieldInClosure_fixing θ σ).mp hσ)
    have hp := coefficient_fixes_constituents N hN χ θ hθ σ hfix
    rw [mem_packetStabilizer]
    ext ψ
    constructor
    · rintro ⟨η, hη, rfl⟩
      simpa only [hp η hη] using hη
    · intro hψ
      exact ⟨ψ, hψ, hp ψ hψ⟩
  have hf := IntermediateField.fixedField_le hle
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hf
  calc
    _ ≤ (characterFieldInClosure θ).map cyclotomicClosure.val :=
      IntermediateField.map_mono cyclotomicClosure.val hf
    _ = θ.field := characterFieldInClosure_lift θ

end Feit.OrdinaryNormalPacketFieldR6
