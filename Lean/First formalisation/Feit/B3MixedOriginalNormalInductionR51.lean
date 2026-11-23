import Feit.B3MixedOriginalSignedRestrictionR50
import Feit.B3MixedOriginalCarrierReturnR50
import Feit.InductionTransport

/-! Literal normal induction for the original mixed carrier.  The pairing
input concerns the original M-line, before choosing any extension to a carrier. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalNormalInductionR51
open CyclicNormCarrier B3MixedOriginalSignedRestrictionR50

variable {A : Type} [Group A] [Finite A]

theorem carrier_cover (N M : Subgroup A) [N.Normal] (h : A)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤) :
    ∀ a : A, ∃ n : N, ∃ y : carrier M h, a = (n : A) * (y : A) := by
  intro a
  obtain ⟨x, rfl⟩ := CyclicQuotientActionExtension.toAmbient_surjective N h hgen a
  exact ⟨x.left, ⟨h ^ Multiplicative.toAdd x.right,
    Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers h _)⟩, rfl⟩

def originalInduced (N M : Subgroup A) (beta : M →* ℂˣ) : N → ℂ :=
  inducedCharacterFunction (M.subgroupOf N)
    (fun m => (beta ⟨((m : N) : A), m.property⟩ : ℂ))

theorem normalInduced_eq_original (N M : Subgroup A) (h : A)
    (hi : carrier M h ⊓ N = M) (beta : M →* ℂˣ)
    (Y : carrier M h →* ℂˣ)
    (hYM : ∀ m : M, Y (Subgroup.inclusion (le_carrier M h) m) = beta m)
    (n : N) : normalInduced N (carrier M h) Y n = originalInduced N M beta n := by
  let H := (carrier M h).subgroupOf N
  let L := M.subgroupOf N
  have hm : ∀ x : N, (MulEquiv.refl N) x ∈ L ↔ x ∈ H := by
    intro x
    constructor
    · intro hx
      exact le_carrier M h hx
    · intro hx
      exact hi.le ⟨hx, x.property⟩
  have hf : (fun c : H => (Y ⟨((c : N) : A), c.property⟩ : ℂ)) =
      (fun c : H => (beta ⟨(((InductionTransport.subgroupEquiv
        (MulEquiv.refl N) H L hm c) : N) : A),
        (InductionTransport.subgroupEquiv (MulEquiv.refl N) H L hm c).property⟩ : ℂ)) := by
    funext c
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (hYM ⟨((c : N) : A), hi.le ⟨c.property, (c : N).property⟩⟩)
  change inducedCharacterFunction H _ n = inducedCharacterFunction L _ n
  rw [hf]
  exact InductionTransport.induced (MulEquiv.refl N) H L hm
    (fun m => (beta ⟨((m : N) : A), m.property⟩ : ℂ)) n

end Feit.B3MixedOriginalNormalInductionR51
