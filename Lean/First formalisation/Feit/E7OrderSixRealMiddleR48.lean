import Feit.RationalExtensionTowerR11

/-! The order-six fixed-parent branch needs its real quadratic lower field,
not rationality. Reuse unique_real_extension through the same odd middle
quotient, and uniqueness to derive ambient invariance. The final cyclic
extension restricts to the exact middle character, whose field equals
that of the original real character. No middle extension or invariance
of a chosen extension is supplied as an input. This is the necessary
field-preserving variant of RationalExtensionTowerR11 for the E7 caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixRealMiddleR48
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N)
  (B : Subgroup A) [B.Normal] (hNB : N ≤ B)

include hNB in
theorem exists_extension_same_field_on_middle
    [IsCyclic (B ⧸ N.subgroupOf B)] [IsCyclic (A ⧸ B)]
    (hodd : Odd (Nat.card (B ⧸ N.subgroupOf B)))
    (hB : BrauerRealisationInput B)
    (hreal : ∀ n : N, star (theta n) = theta n)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n) :
    ∃ X : CharacterExtensions N theta,
      (restriction N theta B hNB X).val.field = theta.field := by
  let thetaB := normalCharacter N theta B hNB
  have hinvB (b : B) (n : N.subgroupOf B) :
      thetaB (conjugationAction (N.subgroupOf B) b n) = thetaB n := by
    change normalCharacter N theta B hNB _ = normalCharacter N theta B hNB _
    rw [normalCharacter_apply, normalCharacter_apply]
    exact hinv (b : A) (Subgroup.subgroupOfEquivOfLe hNB n)
  have hrealB (n : N.subgroupOf B) : star (thetaB n) = thetaB n := by
    change star (normalCharacter N theta B hNB n) = _
    rw [normalCharacter_apply]
    exact hreal (Subgroup.subgroupOfEquivOfLe hNB n)
  obtain ⟨alpha, halphaReal, halphaField, hunique⟩ :=
    unique_real_extension (N.subgroupOf B) thetaB hodd hB hinvB hrealB
  have halphaN (n : N) : alpha.val ⟨n.val, hNB n.property⟩ = theta n := by
    have h := alpha.property ⟨⟨n.val, hNB n.property⟩, n.property⟩
    have he : Subgroup.subgroupOfEquivOfLe hNB
        ⟨⟨n.val, hNB n.property⟩, n.property⟩ = n := Subtype.ext rfl
    simpa only [thetaB, normalCharacter_apply, he] using h
  have halphaInv (a : A) (b : B) :
      alpha.val (conjugationAction B a b) = alpha.val b := by
    let Y : CharacterExtensions (N.subgroupOf B) thetaB :=
      ⟨Irr.domainConjugate (conjugationAction B a) alpha.val, fun n => by
        rw [Irr.domainConjugate_apply]
        let n' : N := conjugationAction N a (Subgroup.subgroupOfEquivOfLe hNB n)
        have he : conjugationAction B a (n : B) = ⟨n'.val, hNB n'.property⟩ :=
          Subtype.ext rfl
        rw [he, halphaN]
        change theta n' = normalCharacter N theta B hNB n
        rw [normalCharacter_apply]
        exact hinv a (Subgroup.subgroupOfEquivOfLe hNB n)⟩
    have hYreal (c : B) : star (Y c) = Y c := by
      change star (Irr.domainConjugate (conjugationAction B a) alpha.val c) = _
      rw [Irr.domainConjugate_apply]
      exact halphaReal _
    have he := congrArg (fun Z : CharacterExtensions (N.subgroupOf B) thetaB => Z b)
      (hunique Y hYreal)
    simpa only [Y, Irr.domainConjugate_apply] using he
  obtain ⟨Z⟩ := CyclicIrreducibleExtension.nonempty_characterExtensions B alpha.val halphaInv
  let X : CharacterExtensions N theta := ⟨Z.val, fun n => by
    rw [← halphaN n]
    exact Z.property ⟨n.val, hNB n.property⟩⟩
  refine ⟨X, ?_⟩
  have he : (restriction N theta B hNB X).val = alpha.val := by
    apply Irr.ext
    intro b
    rw [restriction_apply]
    exact Z.property b
  rw [he, halphaField]
  exact normalCharacter_field N theta B hNB

end Feit.E7OrderSixRealMiddleR48
