import Feit.CoprimeMultiplicitySourceGeometryR2
import Feit.VirtualSelectedIrrR2

/-! Domain stability of actual restriction multiplicities and degrees.

The subgroup is the literal intersection T ∩ H and its action is actual
conjugation by H. Pairings are unchanged by a change of finite group variable.
Virtual coefficients are recovered from those pairings, so an actual trace
expansion has the same invariance. Selection retains any prescribed degree
type. Existence and uniqueness of a selected character, and block provenance,
are not asserted in this auxiliary module. -/

noncomputable section
namespace Feit.RestrictionSelectionDomainR2

section General
variable {G : Type*} [Group G] [Finite G]

/-- Only the second function needs to be fixed for the first pairing slot
to be conjugation invariant. -/
theorem pairing_domain_conjugate (e : MulAut G) (f : G → ℂ)
    (hf : ∀ g, f (e g) = f g) (χ : Irr G) :
    characterInnerProduct (Irr.domainConjugate e χ : G → ℂ) f =
      characterInnerProduct (χ : G → ℂ) f := by
  have he := VirtualFiberProduct.pairing_comp_equiv e (χ : G → ℂ) f
  have hχ : (Irr.domainConjugate e χ : G → ℂ) = fun g => χ (e g) :=
    funext (Irr.domainConjugate_apply e χ)
  rw [hχ]
  simpa only [hf] using he

/-- Literal fixed virtual trace values preserve each signed coefficient. -/
theorem coefficient_domain_conjugate (e : MulAut G) (v : VirtualCharacter G)
    (hv : ∀ g, VirtualCharacter.character v (e g) = VirtualCharacter.character v g)
    (χ : Irr G) : v (Irr.domainConjugate e χ) = v χ := by
  have he := pairing_domain_conjugate e (VirtualCharacter.character v) hv χ
  rw [VirtualCharacter.coefficient_eq_pairing,
    VirtualCharacter.coefficient_eq_pairing] at he
  exact_mod_cast he

theorem coefficientDegree_domain_iff (e : MulAut G) (v : VirtualCharacter G)
    (hv : ∀ g, VirtualCharacter.character v (e g) = VirtualCharacter.character v g)
    (C : ℤ → Prop) (D : ℕ → Prop) (χ : Irr G) :
    VirtualCharacter.coefficientDegreePredicateR2 v C D (Irr.domainConjugate e χ) ↔
      VirtualCharacter.coefficientDegreePredicateR2 v C D χ := by
  unfold VirtualCharacter.coefficientDegreePredicateR2
  rw [coefficient_domain_conjugate e v hv χ, Irr.degree_domainConjugate_r2]

end General

variable {E : Type*} [Group E] [Finite E]
  (T H : Subgroup E) [T.Normal]

/-- The original character restricted to the original intersection. -/
def restrictionValues (ρ : Irr T) : (T ⊓ H : Subgroup E) → ℂ :=
  fun m => ρ ⟨m.val, m.property.1⟩

omit [Finite E] in
theorem restrictionValues_fixed (ρ : Irr T)
    (hinv : ∀ h : H, ∀ t : T, ρ (conjugationAction T h.val t) = ρ t)
    (h : H) (m : (T ⊓ H : Subgroup E)) :
    restrictionValues T H ρ (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h m) =
      restrictionValues T H ρ m :=
  hinv h ⟨m.val, m.property.1⟩

omit [Finite E] in
/-- A prescribed actual ambient extension supplies the normal-character
invariance by its trace conjugacy identity. -/
theorem invariant_of_extension (ρ : Irr T) (X : Irr E)
    (hX : ∀ t : T, X t.val = ρ t) (h : H) (t : T) :
    ρ (conjugationAction T h.val t) = ρ t := by
  rw [← hX, ← hX]
  exact X.apply_conj t.val h.val

/-- The finite restriction pairing itself is H invariant; no multiplicity
invariance assumption or replacement coefficient is used. -/
theorem restriction_pairing_conjugate (ρ : Irr T)
    (hinv : ∀ h : H, ∀ t : T, ρ (conjugationAction T h.val t) = ρ t)
    (h : H) (ψ : Irr (T ⊓ H : Subgroup E)) :
    characterInnerProduct
        (Irr.domainConjugate (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h) ψ)
        (restrictionValues T H ρ) =
      characterInnerProduct (ψ : (T ⊓ H : Subgroup E) → ℂ) (restrictionValues T H ρ) :=
  pairing_domain_conjugate _ _ (restrictionValues_fixed T H ρ hinv h) ψ

/-- Any actual integral trace expansion of the restriction has the same
signed coefficients along the H action. -/
theorem restriction_coefficient_conjugate (ρ : Irr T)
    (hinv : ∀ h : H, ∀ t : T, ρ (conjugationAction T h.val t) = ρ t)
    (v : VirtualCharacter (T ⊓ H : Subgroup E))
    (hv : VirtualCharacter.character v = restrictionValues T H ρ)
    (h : H) (ψ : Irr (T ⊓ H : Subgroup E)) :
    v (Irr.domainConjugate (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h) ψ) =
      v ψ := by
  apply coefficient_domain_conjugate
  rw [hv]
  exact restrictionValues_fixed T H ρ hinv h

/-- Uniqueness among the actual prescribed coefficient and degree type
gives invariance on the literal intersection. -/
theorem selected_values_fixed (ρ : Irr T)
    (hinv : ∀ h : H, ∀ t : T, ρ (conjugationAction T h.val t) = ρ t)
    (v : VirtualCharacter (T ⊓ H : Subgroup E))
    (hv : VirtualCharacter.character v = restrictionValues T H ρ)
    (C : ℤ → Prop) (D : ℕ → Prop) (ψ : Irr (T ⊓ H : Subgroup E))
    (hψ : VirtualCharacter.coefficientDegreePredicateR2 v C D ψ)
    (hunique : ∀ η, VirtualCharacter.coefficientDegreePredicateR2 v C D η → η = ψ)
    (h : H) (m : (T ⊓ H : Subgroup E)) :
    ψ (CoprimeMultiplicitySourceGeometryR2.intersectionAction T H h m) = ψ m := by
  apply UniqueSelectedIrrR2.domain_values_fixed
    (VirtualCharacter.coefficientDegreePredicateR2 v C D) ψ hψ hunique
  intro η hη
  apply (coefficientDegree_domain_iff _ v ?_ C D η).mpr hη
  rw [hv]
  exact restrictionValues_fixed T H ρ hinv h

end Feit.RestrictionSelectionDomainR2
