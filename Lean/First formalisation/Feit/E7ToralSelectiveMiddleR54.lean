import Feit.SelectiveOddExtension
import Feit.PrescribedCyclicOrdinaryExtension

/-! Construct the selective middle extension and one actual ambient X.
The coefficient involution and actual subgroup automorphism are raw inputs;
neither a middle extension, its field, ambient X nor its invariance is given.
This is the missing original toral intermediate composition, not E7 geometry. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7ToralSelectiveMiddleR54
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (rho : Irr N)
  (B : Subgroup A) [B.Normal] (hNB : N ≤ B)

include hNB in
theorem exists_extension_same_field_on_middle
    [IsCyclic (A ⧸ N)] [IsCyclic (B ⧸ N.subgroupOf B)]
    (hodd : Odd (Nat.card (B ⧸ N.subgroupOf B)))
    (hB : BrauerRealisationInput B)
    (hinv : ∀ a : A, ∀ n : N, rho (conjugationAction N a n) = rho n)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (htau : Function.Involutive tau)
    (hroots : ∀ z : cyclotomicClosure,
      z ^ Nat.card (B ⧸ N.subgroupOf B) = 1 → tau z = z⁻¹)
    (j : MulAut B) (hj : (N.subgroupOf B).map j.toMonoidHom = N.subgroupOf B)
    (hrho : ∀ n : N.subgroupOf B,
      (normalCharacter N rho B hNB).closureValue (subgroupAut (N.subgroupOf B) j hj n) =
        tau ((normalCharacter N rho B hNB).closureValue n))
    (hquot : ∀ b : B, QuotientGroup.mk' (N.subgroupOf B) (j b) =
      QuotientGroup.mk' (N.subgroupOf B) b) :
    ∃ X : CharacterExtensions N rho,
      (restriction N rho B hNB X).val.field = rho.field := by
  let rhoB := normalCharacter N rho B hNB
  have hinvB (b : B) (n : N.subgroupOf B) :
      rhoB (conjugationAction (N.subgroupOf B) b n) = rhoB n := by
    change normalCharacter N rho B hNB _ = normalCharacter N rho B hNB _
    rw [normalCharacter_apply, normalCharacter_apply]
    exact hinv (b : A) (Subgroup.subgroupOfEquivOfLe hNB n)
  obtain ⟨alpha, halphaField⟩ := selective_odd_extension
    (N.subgroupOf B) rhoB hodd hB hinvB tau htau hroots j hj hrho hquot
  have halphaN (n : N) : alpha.val ⟨n.val, hNB n.property⟩ = rho n := by
    have h := alpha.property ⟨⟨n.val, hNB n.property⟩, n.property⟩
    have he : Subgroup.subgroupOfEquivOfLe hNB
        ⟨⟨n.val, hNB n.property⟩, n.property⟩ = n := Subtype.ext rfl
    simpa only [rhoB, normalCharacter_apply, he] using h
  obtain ⟨Z⟩ := nonempty_of_invariant_prescribed_restriction
    N rho B hNB alpha.val hinv halphaN
  let X : CharacterExtensions N rho := ⟨Z.val, fun n => by
    rw [← halphaN n]
    exact Z.property ⟨n.val, hNB n.property⟩⟩
  refine ⟨X, ?_⟩
  have he : (restriction N rho B hNB X).val = alpha.val := by
    apply Irr.ext
    intro b
    rw [restriction_apply]
    exact Z.property b
  rw [he, halphaField]
  exact normalCharacter_field N rho B hNB

end Feit.E7ToralSelectiveMiddleR54
