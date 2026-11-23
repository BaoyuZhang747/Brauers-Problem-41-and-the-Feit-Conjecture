import Feit.TrialityCoprimeOriginalComplementR45
import Feit.SubgroupActionRestrictionR8

/-! The SAME corrected root in original triality Step 2 supplies the lower
cyclic action by literal conjugation. Its membership in the original pair
normalizer forces preservation of the original Levi intersection; no separate
lower action or inclusion-square hypothesis is assumed. The retained exact
period and quotient-generator theorem then gives Um = L semidirect <u>, with
its actual multiplication map. This concerns only the coprime component Em;
it makes no splitting claim for the possibly nonsplit three-primary U3. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCoprimeOriginalLowerR47
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open SubgroupActionRestrictionR8

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))
  (u : actualUpper N E) (huH : (u : A) ∈ H)

include huH in
theorem original_conjugation_preserves (c : complement N E u) :
    c ∈ preserves (action N E u) (actualTorus N H E) := by
  intro n
  have hc : (c : actualUpper N E) ∈ actualLower N H E :=
    complement_le_lower N H E u huH c.property
  change (c : actualUpper N E) * (n : actualUpper N E) * (c : actualUpper N E)⁻¹
      ∈ actualLower N H E ↔ (n : actualUpper N E) ∈ actualLower N H E
  constructor
  · intro hn
    have hh := (actualLower N H E).mul_mem
      ((actualLower N H E).mul_mem ((actualLower N H E).inv_mem hc) hn) hc
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh
  · intro hn
    exact (actualLower N H E).mul_mem ((actualLower N H E).mul_mem hc hn)
      ((actualLower N H E).inv_mem hc)

/-- The original cyclic complement acts on the literal Levi intersection. -/
def lowerAction : complement N E u →* MulAut (actualTorus N H E) :=
  (lowerHom (action N E u) (actualTorus N H E) ⊤
    (fun c _ => original_conjugation_preserves N H E u huH c)).comp
      (Subgroup.topEquiv : (⊤ : Subgroup (complement N E u)) ≃* complement N E u).symm.toMonoidHom

@[simp] theorem lowerAction_val (c : complement N E u) (t : actualTorus N H E) :
    (lowerAction N H E u huH c t : actualNormal N E) = action N E u c t := rfl

/-- Any independently described action with the same inclusion square is this action. -/
theorem lowerAction_unique (b : complement N E u →* MulAut (actualTorus N H E))
    (hab : ∀ c t, (b c t : actualNormal N E) = action N E u c t) :
    lowerAction N H E u huH = b := by
  apply MonoidHom.ext
  intro c
  apply MulEquiv.ext
  intro t
  apply Subtype.ext
  exact (hab c t).symm

/-- Literal multiplication identifies the original Um with its split model. -/
def originalLowerEquiv (m : ℕ)
    (hperiod : u^m = 1) (horder : orderOf (preimageMap N E u) = m)
    (hgen : Subgroup.zpowers (preimageMap N E u) = ⊤) :
    (actualTorus N H E) ⋊[lowerAction N H E u huH] (complement N E u) ≃*
      actualLower N H E :=
  (EvenDOriginalAmbientFibreR44.lowerEquiv (action N E u) (actualTorus N H E)
    (lowerAction N H E u huH) (lowerAction_val N H E u huH)).trans
      (TrialityCoprimeOriginalComplementR45.lowerEquiv N H E u
        (lowerAction N H E u huH) (lowerAction_val N H E u huH)
        huH m hperiod horder hgen)

@[simp] theorem originalLowerEquiv_val (m : ℕ)
    (hperiod : u^m = 1) (horder : orderOf (preimageMap N E u) = m)
    (hgen : Subgroup.zpowers (preimageMap N E u) = ⊤)
    (x : (actualTorus N H E) ⋊[lowerAction N H E u huH] (complement N E u)) :
    (originalLowerEquiv N H E u huH m hperiod horder hgen x : actualUpper N E) =
      (x.left : actualUpper N E) * (x.right : actualUpper N E) := rfl

end Feit.TrialityCoprimeOriginalLowerR47
