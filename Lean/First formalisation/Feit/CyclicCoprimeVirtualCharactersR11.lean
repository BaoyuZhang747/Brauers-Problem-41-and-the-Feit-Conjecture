import Feit.CyclicCoprimeVirtualExtensionR11
import Feit.LinearCharacters

/-! The manuscript's prescribed irreducible quotient characters are retained
as literal trace functions. Cyclicity derives their degree one and determinant
line; no linearity premise or replacement twist family is supplied. -/
noncomputable section
namespace Feit.CyclicCoprimeVirtualCharactersR11
variable {E : Type*} [Group E] [Finite E]

def line (tau : Irr E) : E →* ℂˣ := tau.realization.determinantCharacter

theorem line_apply [IsCyclic E] (tau : Irr E) (q : E) :
    (line tau q : ℂ) = tau q := by
  letI : CommGroup E := IsCyclic.commGroup
  have hd := tau.realization.degree_eq_one_of_isMulCommutative
  simpa only [line, Irr.realization_character] using
    (tau.realization.character_eq_determinant_of_degree_one hd q).symm

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)

/-- Literal exc:coprime-virtual values for the entire prescribed Irr family. -/
theorem exists_extension
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (Gamma : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hfixed : ∀ sigma : Gamma, Irr.galoisConjugate hN sigma.val theta = theta)
    (beta : VirtualCharacter A) (d : ℤ)
    (hres : ∀ n : N, VirtualCharacter.character beta (n : A) = (d : ℂ) * theta n)
    (hcoprime : d.natAbs.Coprime (Nat.card (A ⧸ N)))
    (t : Gamma → Irr (A ⧸ N))
    (hreturn : ∀ (sigma : Gamma) (g : A),
      VirtualCharacter.character (VirtualCharacter.galois hA sigma.val beta) g =
        VirtualCharacter.character beta g * t sigma (QuotientGroup.mk' N g)) :
    ∃ X : CharacterExtensions N theta, ∀ (sigma : Gamma) (g : A),
      Irr.galoisConjugate hA sigma.val X.val g =
        X g * t sigma (QuotientGroup.mk' N g) := by
  have ht : ∀ sigma : Gamma, VirtualCharacter.galois hA sigma.val beta =
      VirtualCharacter.twist beta ((line (t sigma)).comp (QuotientGroup.mk' N)) := by
    intro sigma
    apply VirtualCharacter.character_injective
    funext g
    rw [VirtualCharacter.character_twist, MonoidHom.comp_apply, line_apply]
    exact (hreturn sigma g).trans (mul_comm _ _)
  obtain ⟨X, hX⟩ := CyclicCoprimeVirtualExtensionR11.exists_extension N theta hA hN hQ
    hinv Gamma hfixed beta d hres hcoprime (fun sigma => line (t sigma)) ht
  refine ⟨X, ?_⟩
  intro sigma g
  have he := congrArg (fun chi : Irr A => chi g) (hX sigma)
  rw [Irr.twist_apply, MonoidHom.comp_apply, line_apply] at he
  exact he.trans (mul_comm _ _)

end Feit.CyclicCoprimeVirtualCharactersR11
