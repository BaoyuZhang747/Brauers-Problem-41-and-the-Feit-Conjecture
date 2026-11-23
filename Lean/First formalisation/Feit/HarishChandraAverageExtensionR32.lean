import Feit.CyclicCoprimeVirtualExtensionR11
import Feit.OrdinaryVirtualExpansionR2
import Mathlib.Data.Nat.Prime.Basic

/-! The original averaging-extension lemma for an arbitrary ordinary character.
The actual quotient Hom character supplies its degree from the theta pairing.
One determinant correction is chosen before every member of an arbitrary set
of coefficient automorphisms. No homogeneous restriction is assumed. -/
noncomputable section
namespace Feit.HarishChandraAverageExtensionR32

variable {A : Type} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)

private theorem exists_extension_of_pairing
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    {J : Type*} (sigma : J → (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hfixed : ∀ j, FixesFieldInCyclotomicClosure theta.field (sigma j))
    (beta : VirtualCharacter A) (d : ℤ)
    (hpair : characterInnerProduct (theta : N → ℂ)
      (fun n : N => VirtualCharacter.character beta (n : A)) = (d : ℂ))
    (hcoprime : d.natAbs.Coprime (Nat.card (A ⧸ N)))
    (nu : J → (A ⧸ N →* ℂˣ))
    (hreturn : ∀ j, VirtualCharacter.galois hA (sigma j) beta =
      VirtualCharacter.twist beta ((nu j).comp (QuotientGroup.mk' N))) :
    ∃ X : CharacterExtensions N theta, ∀ j,
      Irr.galoisConjugate hA (sigma j) X.val =
        X.val.twist ((nu j).comp (QuotientGroup.mk' N)) := by
  let X0 : CharacterExtensions N theta :=
    Classical.choice (CyclicIrreducibleExtension.nonempty_characterExtensions N theta hinv)
  letI : Representation.IsIrreducible (X0.val.realization.representation.comp N.subtype) :=
    CharacterExtensions.realization_restriction_irreducible N theta X0
  let W := VirtualMultiplicity.characterMap N X0.val.realization.representation beta
  have hR : Representation.character (X0.val.realization.representation.comp N.subtype) =
      (theta : N → ℂ) := by
    rw [CharacterExtensions.realization_restriction_character N theta X0,
      Irr.realization_character]
  have hdegree : VirtualCharacter.degree W = d := by
    have hd := VirtualMultiplicity.degree_eq_pairing N X0.val.realization.representation beta
    rw [hR, hpair] at hd
    exact_mod_cast hd
  have hW : (VirtualCharacter.degree W).natAbs.Coprime (Nat.card (A ⧸ N)) := by
    rw [hdegree]
    exact hcoprime
  refine ⟨CharacterExtensions.twist N theta (CoprimeVirtualDeterminantR11.correction W) X0, ?_⟩
  intro j
  obtain ⟨u, hu⟩ := CyclicCoprimeVirtualExtensionR11.exists_scalar_return N theta hA hN X0
    (sigma j) ((Irr.galoisConjugate_eq_self_iff hN (sigma j) theta).mpr (hfixed j))
  have hWreturn : VirtualCharacter.galois hQ (sigma j) W =
      VirtualCharacter.twist W (u⁻¹ * nu j) := by
    apply VirtualMultiplicityTwistedInputR11.characterMap_return N hA X0.val.realization
      hQ (sigma j) u (nu j) _ beta (hreturn j)
    simpa only [Irr.ofOrdinary_realization] using hu
  exact CoprimeVirtualDeterminantR11.corrected_return hA hQ (QuotientGroup.mk' N)
    X0.val W hW (sigma j) u (nu j) hu hWreturn

/-- One extension of the original theta has all prescribed Sigma returns.
The multiplicity is the actual Hom dimension of the given ordinary psi. -/
theorem average_extension
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (r e : ℕ) (hr : r.Prime) (horder : Nat.card (A ⧸ N) = r ^ e)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (psi : Representation ℂ A V)
    (hmultiplicity : ¬ r ∣ Module.finrank ℂ
      (Representation.IntertwiningMap theta.realization.representation (psi.comp N.subtype)))
    (Sigma : Set (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hSigma : ∀ sigma : Sigma, FixesFieldInCyclotomicClosure theta.field sigma.val)
    (nu : Sigma → (A ⧸ N →* ℂˣ))
    (hreturn : ∀ (sigma : Sigma) (g : A),
      VirtualCharacter.character (VirtualCharacter.galois hA sigma.val
        (OrdinaryVirtualExpansionR2.character psi)) g =
          psi.character g * (nu sigma (QuotientGroup.mk' N g) : ℂ)) :
    ∃ X : CharacterExtensions N theta, ∀ (sigma : Sigma) (g : A),
      Irr.galoisConjugate hA sigma.val X.val g =
        X g * (nu sigma (QuotientGroup.mk' N g) : ℂ) := by
  let beta := OrdinaryVirtualExpansionR2.character psi
  let m : ℕ := Module.finrank ℂ
    (Representation.IntertwiningMap theta.realization.representation (psi.comp N.subtype))
  have hm : characterInnerProduct (theta : N → ℂ) (Representation.character (psi.comp N.subtype)) =
      (m : ℂ) := by
    have he := characterInnerProduct_eq_finrank theta.realization.representation (psi.comp N.subtype)
    change characterInnerProduct theta.realization.character
      (Representation.character (psi.comp N.subtype)) = (m : ℂ) at he
    simpa only [Irr.realization_character] using he
  have hpair : characterInnerProduct (theta : N → ℂ)
      (fun n : N => VirtualCharacter.character beta (n : A)) = ((m : ℤ) : ℂ) := by
    change characterInnerProduct (theta : N → ℂ)
      (fun n : N => psi.character (n : A)) = (m : ℂ) at hm
    simpa only [beta, OrdinaryVirtualExpansionR2.character_values, Int.cast_natCast] using hm
  have hc : m.Coprime r := (hr.coprime_iff_not_dvd.mpr hmultiplicity).symm
  have hcop : (m : ℤ).natAbs.Coprime (Nat.card (A ⧸ N)) := by
    simpa only [Int.natAbs_natCast, horder] using hc.pow_right e
  have hbeta : ∀ sigma : Sigma, VirtualCharacter.galois hA sigma.val beta =
      VirtualCharacter.twist beta ((nu sigma).comp (QuotientGroup.mk' N)) := by
    intro sigma
    apply VirtualCharacter.character_injective
    funext g
    rw [VirtualCharacter.character_twist, MonoidHom.comp_apply]
    change VirtualCharacter.character (VirtualCharacter.galois hA sigma.val beta) g =
      (nu sigma (QuotientGroup.mk' N g) : ℂ) * VirtualCharacter.character beta g
    rw [show VirtualCharacter.character beta = psi.character from
      OrdinaryVirtualExpansionR2.character_values psi]
    exact (hreturn sigma g).trans (mul_comm _ _)
  obtain ⟨X, hX⟩ := exists_extension_of_pairing N theta hA hN hQ hinv
    (fun sigma : Sigma => sigma.val) hSigma beta (m : ℤ) hpair hcop nu hbeta
  refine ⟨X, ?_⟩
  intro sigma g
  have he := congrArg (fun chi : Irr A => chi g) (hX sigma)
  rw [Irr.twist_apply, MonoidHom.comp_apply] at he
  exact he.trans (mul_comm _ _)

end Feit.HarishChandraAverageExtensionR32
