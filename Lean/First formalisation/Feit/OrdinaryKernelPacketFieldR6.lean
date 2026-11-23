import Feit.OrdinaryNormalPacketFieldR6
import Feit.DeterminantRestrictionCountsR4

/-! The normal-packet field lower bound in the original subgroup coordinates.
An injective original inclusion identifies that group with the actual kernel.
The proved Clifford conjugacy and actual pullback preserve constituent value
fields. Thus the setwise packet fixed field lies in each original constituent
field, using only that original group's Brauer realization input. Neither
surjectivity of the kernel-defining homomorphism nor cyclicity is required. -/

noncomputable section
namespace Feit.OrdinaryKernelPacketFieldR6
open DeterminantRestrictionCountsR4 OrdinaryPacketStabilizerR6
open ExtensionReturnFieldDegree

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range) (χ : Irr G) (θ ψ : Irr H)
  (hθ : Irr.LiesAbove j θ χ) (hψ : Irr.LiesAbove j ψ χ)

include hj hker hθ hψ in
theorem constituent_fields_eq : ψ.field = θ.field := by
  have hp (η : Irr H) : (kernelCharacter δ j hj hker η).field = η.field := by
    simp [kernelCharacter, VirtualFiberProduct.pullbackIrr]
  have ht : Irr.LiesAbove δ.ker.subtype (kernelCharacter δ j hj hker θ) χ := by
    unfold Irr.LiesAbove
    rwa [kernel_pairing]
  have hs : Irr.LiesAbove δ.ker.subtype (kernelCharacter δ j hj hker ψ) χ := by
    unfold Irr.LiesAbove
    rwa [kernel_pairing]
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate δ.ker χ
    (kernelCharacter δ j hj hker θ) (kernelCharacter δ j hj hker ψ) ht hs
  rw [← hp ψ, ← hp θ, ← hg]
  have hv : (Irr.automorphism (MulAut.conjNormal g)
      (kernelCharacter δ j hj hker θ) : δ.ker → ℂ) =
      (kernelCharacter δ j hj hker θ : δ.ker → ℂ) ∘ (MulAut.conjNormal g).symm :=
    funext (Irr.automorphism_apply _ _)
  rw [Irr.field, hv]
  exact characterField_comp_eq_of_surjective _ _ (MulAut.conjNormal g).symm.surjective

omit ψ hψ in
include hj hker hθ in
theorem packetFixedField_le_constituent_field (hH : BrauerRealisationInput H) :
    packetFixedField hH {η : Irr H | Irr.LiesAbove j η χ} ≤ θ.field := by
  have hle : (characterFieldInClosure θ).fixingSubgroup ≤
      packetStabilizer hH {η : Irr H | Irr.LiesAbove j η χ} := by
    intro σ hσ
    have hfix : FixesFieldInCyclotomicClosure θ.field σ :=
      (mem_characterFieldInClosure_fixing θ σ).mp hσ
    have hp (η : Irr H) (hη : Irr.LiesAbove j η χ) :
        Irr.galoisConjugate hH σ η = η := by
      apply (Irr.galoisConjugate_eq_self_iff hH σ η).mpr
      rw [constituent_fields_eq δ j hj hker χ θ η hθ hη]
      exact hfix
    rw [mem_packetStabilizer]
    ext η
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      simpa only [hp ξ hξ] using hξ
    · intro hη
      exact ⟨η, hη, hp η hη⟩
  have hf := IntermediateField.fixedField_le hle
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hf
  calc
    _ ≤ (characterFieldInClosure θ).map cyclotomicClosure.val :=
      IntermediateField.map_mono cyclotomicClosure.val hf
    _ = θ.field := characterFieldInClosure_lift θ

end Feit.OrdinaryKernelPacketFieldR6
