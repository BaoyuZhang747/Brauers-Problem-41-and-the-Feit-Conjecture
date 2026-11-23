import Feit.VirtualDeterminantMultiplicityReturn
import Feit.VirtualDeterminantCorrection
import Feit.VirtualFiberProductSource
import Feit.VirtualFiberProductExtensionReturn

/-!
# Virtual determinant: one pair of extensions with a common Galois return

Round08 `exc:virtual-determinant`, lines 9–29. The groups, fibre product,
normal characters and integral virtual character are literal. The displayed
source pairing and K-valuedness are the only virtual-character hypotheses.
Existence of both extensions is prescribed by the source. All additional
parameters are instances of the reviewed published Brauer realization input.

The common quotient E is arbitrary finite. The resulting X and Y are chosen
before the universal quantifier over automorphisms fixing Q(theta).
-/

noncomputable section
namespace Feit.VirtualDeterminant
open VirtualFiberProduct

variable {A B E : Type*} [Group A] [Group B] [Group E]
  [Finite A] [Finite B] [Finite E]

/-- The complete virtual determinant lemma over the concrete cyclotomic closure. -/
theorem extensions_with_common_galois_return
    (πA : A →* E) (πB : B →* E)
    (surjA : Function.Surjective πA) (surjB : Function.Surjective πB)
    (χ : Irr πA.ker) (θ : Irr πB.ker)
    (extendsχ : ∃ X : Irr A, ∀ n : πA.ker, X n.val = χ n)
    (extendsθ : ∃ Y : Irr B, ∀ m : πB.ker, Y m.val = θ m)
    (hfields : χ.field ≤ θ.field)
    (β : VirtualCharacter (Ambient πA πB))
    (hvalues : ∀ d, VirtualCharacter.character β d ∈ θ.field)
    (hpairing : characterInnerProduct
      (fun x : πA.ker × πB.ker => VirtualCharacter.character β (normalInclusion πA πB x))
      (fun x => χ x.1 * star (θ x.2)) = 1)
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (hD : BrauerRealisationInput (Ambient πA πB))
    (hQ : BrauerRealisationInput (Ambient πA πB ⧸ normal πA πB))
    (hE : BrauerRealisationInput E) :
    ∃ X : Irr A, ∃ Y : Irr B,
      (∀ n : πA.ker, X n.val = χ n) ∧
      (∀ m : πB.ker, Y m.val = θ m) ∧
      ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure θ.field σ →
        ∃ a : E →* ℂˣ,
          Irr.galoisConjugate hA σ X = X.twist (a.comp πA) ∧
          Irr.galoisConjugate hB σ Y = Y.twist (a.comp πB) := by
  obtain ⟨X0, extX⟩ := extendsχ
  obtain ⟨Y, extY⟩ := extendsθ
  let hx := fun n : πA.ker => (congrFun X0.realization_character n.val).trans (extX n)
  let hy := fun m : πB.ker => (congrFun Y.realization_character m.val).trans (extY m)
  let v := tensorMultiplicity πA πB surjA surjB χ θ
    X0.realization.representation Y.realization.representation hx hy β
  have hv : VirtualCharacter.degree v = 1 :=
    tensorMultiplicity_degree_one_of_source_pairing πA πB surjA surjB χ θ
      X0.realization.representation Y.realization.representation hx hy β hpairing
  let ℓ := VirtualCharacter.determinant v
  let X := X0.twist (ℓ.comp πA)
  refine ⟨X, Y, ?_, extY, ?_⟩
  · intro n
    change X0.twist (ℓ.comp πA) n.val = χ n
    rw [Irr.twist_apply, MonoidHom.comp_apply, n.property,
      map_one, Units.val_one, one_mul, extX]
  · intro σ hσ
    have hσχ : FixesFieldInCyclotomicClosure χ.field σ :=
      fun z hz => hσ z (hfields hz)
    obtain ⟨u, hX⟩ := exists_extension_return πA surjA χ X0 extX hA σ hσχ
    obtain ⟨t, hY⟩ := exists_extension_return πB surjB θ Y extY hB σ hσ
    have hβ : VirtualCharacter.galois hD σ β = β := by
      apply VirtualCharacter.galois_eq_self
      intro d
      apply hσ
      rw [VirtualCharacter.closureCharacter_coe]
      exact hvalues d
    have hreturn : VirtualCharacter.galois hE σ v =
        VirtualCharacter.twist v (u * t⁻¹)⁻¹ :=
      tensorMultiplicity_inverse_return πA πB surjA surjB χ θ X0 Y extX extY
        hA hB hD hQ hE σ u t hX hY β hβ
    exact ⟨t, corrected_return hA hE πA X0 v hv σ u t hX hreturn, hY⟩

end Feit.VirtualDeterminant
