import Feit.CoprimeVirtualDeterminantR11
import Feit.VirtualMultiplicityTwistedInputR11
import Feit.CyclicIrreducibleExtension
import Feit.CyclicExtensionTorsor
import Feit.ExtensionGaloisActions
import Feit.TensorCharacterNormalization

/-! The actual cyclic coprime-virtual extension of exc:coprime-virtual.
The starting extension, its auxiliary returns, and the quotient multiplicity
are constructed. One determinant correction works for the whole prescribed
coefficient family, including negative virtual multiplicities. -/
noncomputable section
namespace Feit.CyclicCoprimeVirtualExtensionR11
variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N)

/-- Exact restriction determines the signed degree of the actual Hom character. -/
theorem multiplicity_degree {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ A V)
    [Representation.IsIrreducible (R.comp N.subtype)]
    (hR : Representation.character (R.comp N.subtype) = (theta : N → ℂ))
    (beta : VirtualCharacter A) (d : ℤ)
    (hres : ∀ n : N, VirtualCharacter.character beta (n : A) = (d : ℂ) * theta n) :
    VirtualCharacter.degree (VirtualMultiplicity.characterMap N R beta) = d := by
  letI : Representation.IsIrreducible theta.realization.representation :=
    theta.realization.irreducible
  have hrself : characterInnerProduct theta.realization.character
      theta.realization.character = 1 := by
    change characterInnerProduct theta.realization.representation.character
      theta.realization.representation.character = 1
    rw [characterInnerProduct_eq_finrank,
      Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  have hself : characterInnerProduct (theta : N → ℂ) (theta : N → ℂ) = 1 := by
    simpa only [Irr.realization_character] using hrself
  have hp := VirtualMultiplicity.degree_eq_pairing N R beta
  rw [hR, funext hres, characterInnerProduct_const_mul_right, hself, mul_one] at hp
  exact_mod_cast hp

/-- Fixedness of the original normal character derives the extension's return line. -/
theorem exists_scalar_return (hA : BrauerRealisationInput A)
    (hN : BrauerRealisationInput N) (X : CharacterExtensions N theta)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixed : Irr.galoisConjugate hN sigma theta = theta) :
    ∃ u : A ⧸ N →* ℂˣ, Irr.galoisConjugate hA sigma X.val =
      X.val.twist (u.comp (QuotientGroup.mk' N)) := by
  let Y := CharacterExtensions.galois N theta hA sigma
    ((Irr.galoisConjugate_eq_self_iff hN sigma theta).mp hfixed) X
  let u := CharacterExtensions.difference N theta Y X
  refine ⟨u, ?_⟩
  have he := congrArg Subtype.val (CharacterExtensions.difference_smul N theta Y X)
  change X.val.twist (u.comp (QuotientGroup.mk' N)) =
    Irr.galoisConjugate hA sigma X.val at he
  exact he.symm

/-- A single actual extension has every prescribed return in the full family.
Only the registered finite-group Brauer realization inputs remain explicit. -/
theorem exists_extension [IsCyclic (A ⧸ N)]
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (Gamma : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hfixed : ∀ sigma : Gamma, Irr.galoisConjugate hN sigma.val theta = theta)
    (beta : VirtualCharacter A) (d : ℤ)
    (hres : ∀ n : N, VirtualCharacter.character beta (n : A) = (d : ℂ) * theta n)
    (hcoprime : d.natAbs.Coprime (Nat.card (A ⧸ N)))
    (t : Gamma → (A ⧸ N →* ℂˣ))
    (hreturn : ∀ sigma : Gamma, VirtualCharacter.galois hA sigma.val beta =
      VirtualCharacter.twist beta ((t sigma).comp (QuotientGroup.mk' N))) :
    ∃ X : CharacterExtensions N theta, ∀ sigma : Gamma,
      Irr.galoisConjugate hA sigma.val X.val =
        X.val.twist ((t sigma).comp (QuotientGroup.mk' N)) := by
  let X0 : CharacterExtensions N theta :=
    Classical.choice (CyclicIrreducibleExtension.nonempty_characterExtensions N theta hinv)
  letI : Representation.IsIrreducible (X0.val.realization.representation.comp N.subtype) :=
    CharacterExtensions.realization_restriction_irreducible N theta X0
  let W := VirtualMultiplicity.characterMap N X0.val.realization.representation beta
  have hR : Representation.character (X0.val.realization.representation.comp N.subtype) =
      (theta : N → ℂ) := by
    rw [CharacterExtensions.realization_restriction_character N theta X0,
      Irr.realization_character]
  have hdegree : VirtualCharacter.degree W = d :=
    multiplicity_degree N theta X0.val.realization.representation hR beta d hres
  have hW : (VirtualCharacter.degree W).natAbs.Coprime (Nat.card (A ⧸ N)) := by
    rw [hdegree]
    exact hcoprime
  refine ⟨CharacterExtensions.twist N theta (CoprimeVirtualDeterminantR11.correction W) X0, ?_⟩
  intro sigma
  obtain ⟨u, hu⟩ := exists_scalar_return N theta hA hN X0 sigma.val (hfixed sigma)
  have hWreturn : VirtualCharacter.galois hQ sigma.val W =
      VirtualCharacter.twist W (u⁻¹ * t sigma) := by
    apply VirtualMultiplicityTwistedInputR11.characterMap_return N hA X0.val.realization
      hQ sigma.val u (t sigma) _ beta (hreturn sigma)
    simpa only [Irr.ofOrdinary_realization] using hu
  exact CoprimeVirtualDeterminantR11.corrected_return hA hQ (QuotientGroup.mk' N)
    X0.val W hW sigma.val u (t sigma) hu hWreturn

end Feit.CyclicCoprimeVirtualExtensionR11
