import Feit.ExtensionGaloisActions
import Feit.CyclicExtensionTorsor

/-! Extension returns on a prescribed surjective quotient, without cyclicity. -/

noncomputable section
namespace Feit.VirtualFiberProduct

variable {A E : Type*} [Group A] [Group E] [Finite A]

/-- An actual return line on A/ker π transports to the original E. The
normal-character fixedness is used to construct the conjugate extension;
transitivity follows from the proved ordinary extension torsor. -/
theorem exists_extension_return (π : A →* E) (hπ : Function.Surjective π)
    (χ : Irr π.ker) (X : Irr A) (hX : ∀ n : π.ker, X n.val = χ n)
    (hA : BrauerRealisationInput A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure χ.field σ) :
    ∃ u : E →* ℂˣ, Irr.galoisConjugate hA σ X = X.twist (u.comp π) := by
  let x : CharacterExtensions π.ker χ := ⟨X, hX⟩
  let y := CharacterExtensions.galois π.ker χ hA σ hσ x
  obtain ⟨ℓ, hℓ, _⟩ := CharacterExtensions.existsUnique_twist π.ker χ x y
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let u := ℓ.comp e.symm.toMonoidHom
  have he (a : A) : e.symm (π a) = QuotientGroup.mk' π.ker a := by
    change e.symm (e (QuotientGroup.mk' π.ker a)) = _
    exact e.symm_apply_apply _
  have hu : u.comp π = ℓ.comp (QuotientGroup.mk' π.ker) := by
    apply MonoidHom.ext
    intro a
    change ℓ (e.symm (π a)) = ℓ (QuotientGroup.mk' π.ker a)
    rw [he]
  refine ⟨u, ?_⟩
  have hv := congrArg Subtype.val hℓ
  change X.twist (ℓ.comp (QuotientGroup.mk' π.ker)) = Irr.galoisConjugate hA σ X at hv
  rw [hu]
  exact hv.symm

end Feit.VirtualFiberProduct
