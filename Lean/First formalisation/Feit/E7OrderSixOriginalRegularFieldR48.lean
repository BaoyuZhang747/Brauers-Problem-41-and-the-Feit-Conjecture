import Feit.CharacterExtensionRestriction
import Feit.UniqueSelectedIrrR2

/-! The faithful order-six manuscript's field step for the SAME glued P.
Its restrictions to the regular subgroup and the normal/field subgroup are
K-valued. Their common normal restriction is irreducible, so the actual
Galois difference line is trivial on both subgroups and therefore everywhere.
This uses the retained extension torsor and does not infer traces of products
from separate trace values. The two restrictions are intermediate outputs
of the regular and odd constructions, not the whole matched conclusion. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalRegularFieldR48
open CharacterExtensions

variable {A : Type} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N)
  (D B : Subgroup A) (hND : N ≤ D) (hNB : N ≤ B) (hcover : D ⊔ B=⊤)
  (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) [NumberField K]
  (hK : K ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
  (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
  (hB : BrauerRealisationInput B)
  (hXD : (restriction N theta D hND X).val.field ≤ K)
  (hXB : (restriction N theta B hNB X).val.field ≤ K)

include hcover hK htheta hA hD hB hXD hXB in
theorem original_same_extension_field : X.val.field ≤ K := by
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hA X.val K hK).mpr
  intro sigma
  have hfixK : FixesFieldInCyclotomicClosure K sigma.val := by
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property z
      ((IntermediateField.mem_restrict hK z).mpr hz)
  have hfix : FixesFieldInCyclotomicClosure theta.field sigma.val :=
    fun z hz => hfixK z (htheta hz)
  let Y := galois N theta hA sigma.val hfix X
  let ell := difference N theta Y X
  have hrest (E : Subgroup A) (hNE : N ≤ E) (hE : BrauerRealisationInput E)
      (hXE : (restriction N theta E hNE X).val.field ≤ K) :
      restriction N theta E hNE Y=restriction N theta E hNE X := by
    rw [show Y=galois N theta hA sigma.val hfix X from rfl,
      restriction_galois N theta E hNE hA hE sigma.val hfix]
    apply Subtype.ext
    exact (Irr.galoisConjugate_eq_self_iff hE sigma.val _).mpr
      (fun z hz => hfixK z (hXE hz))
  have hline (E : Subgroup A) (hNE : N ≤ E) (hE : BrauerRealisationInput E)
      (hXE : (restriction N theta E hNE X).val.field ≤ K) :
      ell.comp (quotientInclusion N E)=1 := by
    change (difference N theta Y X).comp (quotientInclusion N E)=1
    rw [← restriction_difference N theta E hNE Y X,hrest E hNE hE hXE]
    have hunit : (1 : E ⧸ N.subgroupOf E →* ℂˣ) •
        restriction N theta E hNE X=restriction N theta E hNE X := by
      apply CharacterExtensions.ext
      intro a
      rw [CharacterExtensions.smul_apply,MonoidHom.one_apply]
      simp
    have hd := smul_difference (N.subgroupOf E)
      (normalCharacter N theta E hNE) (1 : E ⧸ N.subgroupOf E →* ℂˣ)
      (restriction N theta E hNE X)
    rw [hunit] at hd
    exact hd
  have hkill (E : Subgroup A) (hE : ell.comp (quotientInclusion N E)=1) :
      E ≤ (ell.comp (QuotientGroup.mk' N)).ker := by
    intro x hx
    have he := DFunLike.congr_fun hE (QuotientGroup.mk' (N.subgroupOf E) ⟨x,hx⟩)
    simpa only [MonoidHom.mem_ker,MonoidHom.comp_apply,quotientInclusion_mk,
      MonoidHom.one_apply] using he
  have hall : (ell.comp (QuotientGroup.mk' N)).ker=⊤ := by
    apply top_unique
    rw [← hcover]
    exact sup_le (hkill D (hline D hND hD hXD)) (hkill B (hline B hNB hB hXB))
  have hell : ell=1 := by
    apply MonoidHom.ext
    intro q
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N q
    exact (show a ∈ (ell.comp (QuotientGroup.mk' N)).ker from hall.symm ▸ Subgroup.mem_top a)
  have he := difference_smul N theta Y X
  change ell • X=Y at he
  have hunit : (1 : A ⧸ N →* ℂˣ) • X=X := by
    apply CharacterExtensions.ext
    intro a
    rw [CharacterExtensions.smul_apply,MonoidHom.one_apply]
    simp
  rw [hell,hunit] at he
  exact (congrArg Subtype.val he).symm

end Feit.E7OrderSixOriginalRegularFieldR48
