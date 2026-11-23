import Feit.KernelComplementR23
import Feit.CharacterExtensionPreimage
import Feit.EvenDOriginalAmbientFibreR44
import Feit.ComplementTransport

/-! The corrected cyclic root in original triality Step2 gives an actual
complement in Am, the full preimage of Em. Its period and exact quotient
generator imply the complement; no splitting or abstract ambient
equivalence is assumed. Multiplication is then the retained Mathlib
semidirect equivalence. Since the SAME root belongs to the original pair
normalizer, the literal lower subgroup corresponds to Um. These statements
do not apply a split model to the possibly nonsplit three-primary U3.

The original Steinberg/Lang correction supplies the period, projected order
and normalizer membership; it is not reconstructed as background here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityCoprimeOriginalComplementR45
open CharacterExtensions

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))

abbrev actualUpper := quotientPreimage N E
abbrev actualNormal := N.subgroupOf (actualUpper N E)
abbrev actualLower := H.subgroupOf (actualUpper N E)
abbrev actualTorus := (actualLower N H E).subgroupOf (actualNormal N E)

variable (u : actualUpper N E)

abbrev complement : Subgroup (actualUpper N E) := Subgroup.zpowers u

def action : complement N E u →* MulAut (actualNormal N E) :=
  (actualNormal N E).normalizerMonoidHom.comp
    (Subgroup.inclusion ((actualNormal N E).normalizer_eq_top ▸ le_top))

@[simp] theorem action_val (c : complement N E u) (n : actualNormal N E) :
    (action N E u c n : actualUpper N E) =
      (c : actualUpper N E) * (n : actualUpper N E) * (c : actualUpper N E)⁻¹ := rfl

theorem projected_complement_bijective (m : ℕ)
    (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
    (hgen : Subgroup.zpowers (preimageMap N E u)=⊤) :
    Function.Bijective ((preimageMap N E).domRestrict (complement N E u)) := by
  have huorder : orderOf u=m := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one hperiod) (by
      have hd := orderOf_map_dvd (preimageMap N E) u
      rwa [horder] at hd)
  have hsurj : Function.Surjective
      ((preimageMap N E).domRestrict (complement N E u)) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.domRestrict_range, MonoidHom.map_zpowers]
    exact hgen
  have hcard : Nat.card (complement N E u)=Nat.card E := by
    rw [Nat.card_zpowers, huorder]
    exact horder.symm.trans (orderOf_eq_card_of_zpowers_eq_top hgen)
  exact (Nat.bijective_iff_surjective_and_card _).mpr ⟨hsurj,hcard⟩

theorem original_complement (m : ℕ)
    (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
    (hgen : Subgroup.zpowers (preimageMap N E u)=⊤) :
    (actualNormal N E).IsComplement' (complement N E u) := by
  change (N.subgroupOf (quotientPreimage N E)).IsComplement' (complement N E u)
  rw [← preimageMap_kernel N E]
  exact KernelComplementR23.kernel_isComplement (preimageMap N E)
    (complement N E u) (projected_complement_bijective N E u m hperiod horder hgen)

def ambientEquiv (m : ℕ)
    (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
    (hgen : Subgroup.zpowers (preimageMap N E u)=⊤) :
    (actualNormal N E) ⋊[action N E u] (complement N E u) ≃* actualUpper N E :=
  SemidirectProduct.mulEquivSubgroup
    (original_complement N E u m hperiod horder hgen)

@[simp] theorem ambientEquiv_apply (m : ℕ)
    (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
    (hgen : Subgroup.zpowers (preimageMap N E u)=⊤)
    (x : (actualNormal N E) ⋊[action N E u] (complement N E u)) :
    ambientEquiv N E u m hperiod horder hgen x =
      (x.left : actualUpper N E) * (x.right : actualUpper N E) := rfl

theorem complement_le_lower (huH : (u : A)∈H) :
    complement N E u ≤ actualLower N H E :=
  Subgroup.zpowers_le.mpr huH

variable (b : complement N E u →* MulAut (actualTorus N H E))
  (hab : ∀ c t, (b c t : actualNormal N E) = action N E u c t)

theorem lower_preimage (huH : (u : A)∈H) (m : ℕ)
    (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
    (hgen : Subgroup.zpowers (preimageMap N E u)=⊤) :
    (actualLower N H E).comap (ambientEquiv N E u m hperiod horder hgen).toMonoidHom =
      EvenDOriginalAmbientFibreR44.lower (action N E u) (actualTorus N H E) b hab := by
  ext x
  change (x.left : actualUpper N E) * (x.right : actualUpper N E) ∈ actualLower N H E ↔
    (x.left : actualUpper N E) ∈ actualLower N H E
  have hr := complement_le_lower N H E u huH x.right.property
  constructor
  · intro hx
    have hh := (actualLower N H E).mul_mem hx ((actualLower N H E).inv_mem hr)
    simpa only [mul_inv_cancel_right] using hh
  · intro hx
    exact (actualLower N H E).mul_mem hx hr

/-- The same literal lower subgroup, not merely its automorphism image. -/
def lowerEquiv (huH : (u : A)∈H) (m : ℕ)
    (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
    (hgen : Subgroup.zpowers (preimageMap N E u)=⊤) :
    EvenDOriginalAmbientFibreR44.lower (action N E u) (actualTorus N H E) b hab ≃*
      actualLower N H E :=
  (MulEquiv.subgroupCongr (lower_preimage N H E u b hab huH m hperiod horder hgen).symm).trans
    (ComplementTransport.factorEquiv (ambientEquiv N E u m hperiod horder hgen)
      (actualLower N H E))

@[simp] theorem lowerEquiv_val (huH : (u : A)∈H) (m : ℕ)
    (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
    (hgen : Subgroup.zpowers (preimageMap N E u)=⊤)
    (x : EvenDOriginalAmbientFibreR44.lower
      (action N E u) (actualTorus N H E) b hab) :
    (lowerEquiv N H E u b hab huH m hperiod horder hgen x : actualUpper N E) =
      ambientEquiv N E u m hperiod horder hgen x := rfl

end Feit.TrialityCoprimeOriginalComplementR45
