import Feit.E7OrderSixParentTwistR49
import Feit.MatchedTensorNormal

/-! Original mixed-factor nonextension obstruction. Every D-extension of
the SAME normal character is a quotient-line twist of the actual parent.
An index-two quotient is fixed by the original field automorphism, so no
such twist can be field fixed when that parent is exchanged. Any ambient
extension would restrict to such a fixed D-extension, a contradiction.
The retained quotient-fixed helper is reused verbatim, not reproved. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixNonextensionR49

local macro "retainedParentQuotientFixed" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Feit.E7OrderSixParentTwistR49
    `Feit.E7OrderSixParentTwistR49.quotient_fixed))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OrderSixParentTwistR49
    `Feit.E7OrderSixParentTwistR49.quotient_fixed
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact retained quotient-fixed helper"

variable {D : Type} [Group D] [Finite D]
  (S : Subgroup D) [S.Normal] (hindex : Nat.card (D ⧸ S)=2)
  (phi : MulAut D) (phiS : MulAut S)
  (hphi : ∀ s : S, phi (s : D)=(phiS s : D))

include hindex hphi in
theorem no_fixed_extension
    (theta : Irr S) (X : CharacterExtensions S theta)
    (hnotfixed : ¬ ∀ d : D, X (phi d)=X d) :
    ¬ ∃ Y : CharacterExtensions S theta, ∀ d : D, Y (phi d)=Y d := by
  rintro ⟨Y,hY⟩
  let ell := CharacterExtensions.difference S theta Y X
  have htwist (d : D) : Y d=(ell (QuotientGroup.mk' S d) : ℂ)*X d := by
    have hh := congrArg (fun Z : CharacterExtensions S theta => Z d)
      (CharacterExtensions.difference_smul S theta Y X)
    rw [CharacterExtensions.smul_apply] at hh
    exact hh.symm
  apply hnotfixed
  intro d
  have he : (ell (QuotientGroup.mk' S d) : ℂ)*X (phi d)=
      (ell (QuotientGroup.mk' S d) : ℂ)*X d := by
    calc
      _=Y (phi d) := by
        rw [htwist,retainedParentQuotientFixed S hindex phi phiS hphi]
      _=Y d := hY d
      _=_ := htwist d
  exact mul_left_cancel₀ (ell (QuotientGroup.mk' S d)).ne_zero he

include hindex hphi in
/-- Literal ambient restriction derives the forbidden fixed D-extension. -/
theorem no_ambient_extension
    {I : Type} [Group I] (j : D →* I) (h : I)
    (hconj : ∀ d : D, j (phi d)=h*j d*h⁻¹)
    (theta : OrdinaryIrreducibleCharacter S)
    (chi : OrdinaryIrreducibleCharacter D)
    (hrestrict : ∀ s : S, chi.character (s : D)=theta.character s)
    (hnotfixed : ¬ ∀ d : D, chi.character (phi d)=chi.character d) :
    ¬ ∃ R : OrdinaryIrreducibleCharacter I,
      ∀ s : S, R.character (j (s : D))=theta.character s := by
  rintro ⟨R,hR⟩
  letI : Nonempty (Fin R.dimension) := ⟨⟨0,R.degree_pos⟩⟩
  let R0 := R.representation.comp j
  letI : Representation.IsIrreducible theta.representation := theta.irreducible
  letI : Representation.IsIrreducible (R0.comp S.subtype) := by
    apply MatchedTensorNormal.isIrreducible_of_character_eq theta.representation
    funext s
    exact (hR s).symm
  letI : Representation.IsIrreducible R0 :=
    CyclicIrreducibleExtension.irreducible_of_restriction S R0
  let chiR : OrdinaryIrreducibleCharacter D :=
    ⟨R.dimension,R0,inferInstance⟩
  let X : CharacterExtensions S (Irr.ofOrdinary theta) :=
    ⟨Irr.ofOrdinary chi,hrestrict⟩
  let Y : CharacterExtensions S (Irr.ofOrdinary theta) :=
    ⟨Irr.ofOrdinary chiR,hR⟩
  apply no_fixed_extension S hindex phi phiS hphi (Irr.ofOrdinary theta) X hnotfixed
  refine ⟨Y,?_⟩
  intro d
  change R.character (j (phi d))=R.character (j d)
  rw [hconj]
  exact R.character_conj (j d) h

set_option pp.maxSteps 20000 in
#check no_fixed_extension
set_option pp.maxSteps 20000 in
#check no_ambient_extension
end Feit.E7OrderSixNonextensionR49
