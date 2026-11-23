import Feit.E7OrderSixNonextensionR49

/-! Generic hypothesis (i) of the mixed-factor proposition forces
nonextension. The SAME given parent is exchanged by the nontrivial
quotient line; retained extension-torsor freeness proves nonfixity.
The actual ambient obstruction then applies to its literal restriction.
No original order-six family, field equality or new source outcome is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedGivenNonextensionR49

variable {D : Type} [Group D] [Finite D]

theorem exchanged_extension_not_fixed
    (S : Subgroup D) [S.Normal] (theta : Irr S)
    (X : CharacterExtensions S theta) (lambda : D⧸S →* ℂˣ)
    (hlambda : lambda≠1) (phi : MulAut D)
    (hexchange : ∀ d : D, X (phi d)=(lambda (QuotientGroup.mk' S d) : ℂ)*X d) :
    ¬ ∀ d : D, X (phi d)=X d := by
  intro hfixed
  have he : lambda • X=X := by
    apply CharacterExtensions.ext S theta
    intro d
    rw [CharacterExtensions.smul_apply]
    exact (hexchange d).symm.trans (hfixed d)
  obtain ⟨ell,_,hunique⟩ := CharacterExtensions.existsUnique_twist S theta X X
  apply hlambda
  exact (hunique lambda he).trans (hunique 1 (one_smul (D⧸S →* ℂˣ) X)).symm

theorem given_parent_not_fixed
    (S : Subgroup D) [S.Normal]
    (rho : OrdinaryIrreducibleCharacter S) (chi : OrdinaryIrreducibleCharacter D)
    (hrestrict : ∀ s : S, chi.character (s : D)=rho.character s)
    (lambda : D⧸S →* ℂˣ) (hlambda : lambda≠1) (phi : MulAut D)
    (hexchange : ∀ d : D,
      chi.character (phi d)=(lambda (QuotientGroup.mk' S d) : ℂ)*chi.character d) :
    ¬ ∀ d : D, chi.character (phi d)=chi.character d := by
  let X : CharacterExtensions S (Irr.ofOrdinary rho) := ⟨Irr.ofOrdinary chi,hrestrict⟩
  exact exchanged_extension_not_fixed S (Irr.ofOrdinary rho) X lambda hlambda phi hexchange

theorem given_parent_no_ambient_extension
    (S : Subgroup D) [S.Normal] (hindex : Nat.card (D⧸S)=2)
    (phi : MulAut D) (phiS : MulAut S)
    (hphi : ∀ s : S, phi (s : D)=(phiS s : D))
    (rho : OrdinaryIrreducibleCharacter S) (chi : OrdinaryIrreducibleCharacter D)
    (hrestrict : ∀ s : S, chi.character (s : D)=rho.character s)
    (lambda : D⧸S →* ℂˣ) (hlambda : lambda≠1)
    (hexchange : ∀ d : D,
      chi.character (phi d)=(lambda (QuotientGroup.mk' S d) : ℂ)*chi.character d)
    {I : Type} [Group I] (j : D→*I) (h : I)
    (hconj : ∀ d : D, j (phi d)=h*j d*h⁻¹) :
    ¬ ∃ R : OrdinaryIrreducibleCharacter I,
      ∀ s : S, R.character (j (s : D))=rho.character s :=
  E7OrderSixNonextensionR49.no_ambient_extension S hindex phi phiS hphi j h hconj
    rho chi hrestrict (given_parent_not_fixed S rho chi hrestrict lambda hlambda phi hexchange)

#check exchanged_extension_not_fixed
#check given_parent_not_fixed
set_option pp.maxSteps 20000 in
#check given_parent_no_ambient_extension
end Feit.E7MixedGivenNonextensionR49
