import Feit.VirtualDeterminantTheorem

/-!
# The specified determinant-corrected extensions

This exposes the actual choice used in the proof of the virtual determinant
lemma, so the centralizer corollary can prove a further property of the same
extensions rather than of an unrelated existential pair.
-/

noncomputable section
namespace Feit.VirtualDeterminant
open VirtualFiberProduct

variable {A B E : Type*} [Group A] [Group B] [Group E]
  [Finite A] [Finite B] [Finite E]
  (πA : A →* E) (πB : B →* E)
  (surjA : Function.Surjective πA) (surjB : Function.Surjective πB)
  (χ : Irr πA.ker) (θ : Irr πB.ker) (X0 : Irr A) (Y : Irr B)
  (extX : ∀ n : πA.ker, X0 n.val = χ n)
  (extY : ∀ m : πB.ker, Y m.val = θ m)
  (β : VirtualCharacter (Ambient πA πB))

def multiplicity : VirtualCharacter E :=
  tensorMultiplicity πA πB surjA surjB χ θ
    X0.realization.representation Y.realization.representation
    (fun n => (congrFun X0.realization_character n.val).trans (extX n))
    (fun m => (congrFun Y.realization_character m.val).trans (extY m)) β

def correction : E →* ℂˣ :=
  VirtualCharacter.determinant (multiplicity πA πB surjA surjB χ θ X0 Y extX extY β)

def correctedUpper : Irr A :=
  X0.twist ((correction πA πB surjA surjB χ θ X0 Y extX extY β).comp πA)

omit [Finite E] in
theorem correctedUpper_restrict (n : πA.ker) :
    correctedUpper πA πB surjA surjB χ θ X0 Y extX extY β n.val = χ n := by
  rw [correctedUpper, Irr.twist_apply, MonoidHom.comp_apply,
    n.property, map_one, Units.val_one, one_mul, extX]

omit [Finite E] in
theorem multiplicity_degree_one
    (hpairing : characterInnerProduct
      (fun x : πA.ker × πB.ker => VirtualCharacter.character β (normalInclusion πA πB x))
      (fun x => χ x.1 * star (θ x.2)) = 1) :
    VirtualCharacter.degree (multiplicity πA πB surjA surjB χ θ X0 Y extX extY β) = 1 :=
  tensorMultiplicity_degree_one_of_source_pairing πA πB surjA surjB χ θ
    X0.realization.representation Y.realization.representation _ _ β hpairing

/-- The literal determinant correction simultaneously has all source Galois returns. -/
theorem chosen_extensions_common_return
    (hfields : χ.field ≤ θ.field)
    (hvalues : ∀ d, VirtualCharacter.character β d ∈ θ.field)
    (hpairing : characterInnerProduct
      (fun x : πA.ker × πB.ker => VirtualCharacter.character β (normalInclusion πA πB x))
      (fun x => χ x.1 * star (θ x.2)) = 1)
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (hD : BrauerRealisationInput (Ambient πA πB))
    (hQ : BrauerRealisationInput (Ambient πA πB ⧸ normal πA πB))
    (hE : BrauerRealisationInput E)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) :
    ∃ a : E →* ℂˣ,
      Irr.galoisConjugate hA σ
          (correctedUpper πA πB surjA surjB χ θ X0 Y extX extY β) =
        (correctedUpper πA πB surjA surjB χ θ X0 Y extX extY β).twist (a.comp πA) ∧
      Irr.galoisConjugate hB σ Y = Y.twist (a.comp πB) := by
  have hσχ : FixesFieldInCyclotomicClosure χ.field σ := fun z hz => hσ z (hfields hz)
  obtain ⟨u, hX⟩ := exists_extension_return πA surjA χ X0 extX hA σ hσχ
  obtain ⟨t, hY⟩ := exists_extension_return πB surjB θ Y extY hB σ hσ
  have hβ : VirtualCharacter.galois hD σ β = β := by
    apply VirtualCharacter.galois_eq_self
    intro d
    apply hσ
    rw [VirtualCharacter.closureCharacter_coe]
    exact hvalues d
  have hreturn := tensorMultiplicity_inverse_return πA πB surjA surjB χ θ X0 Y extX extY
    hA hB hD hQ hE σ u t hX hY β hβ
  exact ⟨t, corrected_return hA hE πA X0
    (multiplicity πA πB surjA surjB χ θ X0 Y extX extY β)
    (multiplicity_degree_one πA πB surjA surjB χ θ X0 Y extX extY β hpairing)
    σ u t hX hreturn, hY⟩

end Feit.VirtualDeterminant
