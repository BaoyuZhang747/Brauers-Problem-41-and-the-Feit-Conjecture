import Feit.CyclicCoprimeVirtualExtensionR11

/-! The same virtual multiplicity-one character supplies one extension with
all prescribed coefficient returns. The original mixed B3 Alvis--Curtis sum
has pairing one; its entire normal restriction need not be irreducible.
Only the degree step differs from the retained cyclic determinant caller.
The ordinary/source construction of the signed sum remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalVirtualReturnR50

variable {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : Irr N)

/-- The extension is chosen once, before the coefficient automorphism, and
has exactly the given return family on the actual cyclic quotient. -/
theorem original_virtual_return [IsCyclic (A ⧸ N)]
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (Gamma : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hfixed : ∀ sigma : Gamma, Irr.galoisConjugate hN sigma.val theta = theta)
    (Xi : VirtualCharacter A)
    (hpair : characterInnerProduct (theta : N → ℂ)
      (fun n : N => VirtualCharacter.character Xi (n : A)) = 1)
    (nu : Gamma → (A ⧸ N →* ℂˣ))
    (hreturn : ∀ sigma : Gamma, VirtualCharacter.galois hA sigma.val Xi =
      VirtualCharacter.twist Xi ((nu sigma).comp (QuotientGroup.mk' N))) :
    ∃ X : CharacterExtensions N theta, ∀ sigma : Gamma,
      Irr.galoisConjugate hA sigma.val X.val =
        X.val.twist ((nu sigma).comp (QuotientGroup.mk' N)) := by
  let X0 : CharacterExtensions N theta :=
    Classical.choice (CyclicIrreducibleExtension.nonempty_characterExtensions N theta hinv)
  letI : Representation.IsIrreducible (X0.val.realization.representation.comp N.subtype) :=
    CharacterExtensions.realization_restriction_irreducible N theta X0
  let W := VirtualMultiplicity.characterMap N X0.val.realization.representation Xi
  have hR : Representation.character (X0.val.realization.representation.comp N.subtype) =
      (theta : N → ℂ) := by
    rw [CharacterExtensions.realization_restriction_character N theta X0,
      Irr.realization_character]
  have hdegree : VirtualCharacter.degree W = 1 :=
    VirtualMultiplicity.degree_one N X0.val.realization.representation Xi
      (by simpa only [hR] using hpair)
  have hW : (VirtualCharacter.degree W).natAbs.Coprime (Nat.card (A ⧸ N)) := by
    rw [hdegree]
    exact Nat.coprime_one_left _
  refine ⟨CharacterExtensions.twist N theta (CoprimeVirtualDeterminantR11.correction W) X0, ?_⟩
  intro sigma
  obtain ⟨u, hu⟩ := CyclicCoprimeVirtualExtensionR11.exists_scalar_return
    N theta hA hN X0 sigma.val (hfixed sigma)
  have hWreturn : VirtualCharacter.galois hQ sigma.val W =
      VirtualCharacter.twist W (u⁻¹ * nu sigma) := by
    apply VirtualMultiplicityTwistedInputR11.characterMap_return N hA X0.val.realization
      hQ sigma.val u (nu sigma) _ Xi (hreturn sigma)
    simpa only [Irr.ofOrdinary_realization] using hu
  exact CoprimeVirtualDeterminantR11.corrected_return hA hQ (QuotientGroup.mk' N)
    X0.val W hW sigma.val u (nu sigma) hu hWreturn

set_option pp.maxSteps 20000 in
#check Feit.B3MixedOriginalVirtualReturnR50.original_virtual_return
end Feit.B3MixedOriginalVirtualReturnR50
