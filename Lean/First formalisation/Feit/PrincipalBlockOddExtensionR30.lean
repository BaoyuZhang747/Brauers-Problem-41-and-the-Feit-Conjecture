import Feit.DudasMallePrincipalExtensionInputR30
import Feit.CharacterExtensionRestriction
import Feit.OddDualityTheorem

/-! The displayed final character argument for even-exponent G2[1].
Within-block uniqueness is an output of Dudas--Malle, not an assumed
invariance or rational full extension. All normal subgroups are literal. -/
noncomputable section
set_option Elab.async false
namespace Feit.PrincipalBlockOddExtensionR30
open CharacterExtensions ModularBlocks DudasMallePrincipalExtensionInputR30

variable {ell : ℕ} [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell)
  (F : IntermediateField ℚ ℂ) [NumberField F]
  {A : Type} [Group A] [Finite A]
  (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B) (theta : Irr N)

/-- Conjugation preserves the same principal-block extension by uniqueness. -/
theorem principal_extension_invariant
    (hSerre : C.SerreLatticeIndependenceInput)
    (b : Block C.field B) (hb : PrincipalAt C F b)
    (X : CharacterExtensions (N.subgroupOf B) (normalCharacter N theta B hNB))
    (hX : C.OrdinarySupportedAt F b X.val)
    (hunique : ∀ Y : CharacterExtensions (N.subgroupOf B) (normalCharacter N theta B hNB),
      C.OrdinarySupportedAt F b Y.val → Y = X)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n) :
    ∀ a : A, ∀ x : B, X.val (conjugationAction B a x) = X.val x := by
  intro a x
  let e : MulAut B := conjugationAction B a
  have hrestriction (n : N.subgroupOf B) :
      VirtualFiberProduct.pullbackIrr e X.val (n : B) = normalCharacter N theta B hNB n := by
    let m : N.subgroupOf B := ⟨e (n : B), by
      change a * ((n : B) : A) * a⁻¹ ∈ N
      exact (conjugationAction N a ⟨((n : B) : A), n.property⟩).property⟩
    have hm : Subgroup.subgroupOfEquivOfLe hNB m =
        conjugationAction N a (Subgroup.subgroupOfEquivOfLe hNB n) := by
      apply Subtype.ext
      rfl
    rw [VirtualFiberProduct.pullbackIrr_apply]
    change X.val (m : B) = normalCharacter N theta B hNB n
    rw [X.property m, normalCharacter_apply, normalCharacter_apply, hm]
    exact hinv a (Subgroup.subgroupOfEquivOfLe hNB n)
  let Y : CharacterExtensions (N.subgroupOf B) (normalCharacter N theta B hNB) :=
    ⟨VirtualFiberProduct.pullbackIrr e X.val, hrestriction⟩
  have hY : C.OrdinarySupportedAt F b Y.val := by
    change C.OrdinarySupportedAt F b (VirtualFiberProduct.pullbackIrr e X.val)
    exact (ordinarySupportedAt_principal_pullback_iff C F hSerre e.symm b hb X.val).mpr hX
  have heq := congrArg (fun Z : CharacterExtensions (N.subgroupOf B)
    (normalCharacter N theta B hNB) => Z.val x) (hunique Y hY)
  simpa only [Y, VirtualFiberProduct.pullbackIrr_apply, e] using heq

/-- The same principal-block character extends rationally across the odd quotient. -/
theorem exists_rational_extension [IsCyclic (A ⧸ B)]
    (hodd : Odd (Nat.card (A ⧸ B))) (hBA : BrauerRealisationInput A)
    (hSerre : C.SerreLatticeIndependenceInput)
    (b : Block C.field B) (hb : PrincipalAt C F b)
    (X : CharacterExtensions (N.subgroupOf B) (normalCharacter N theta B hNB))
    (hX : C.OrdinarySupportedAt F b X.val)
    (hunique : ∀ Y : CharacterExtensions (N.subgroupOf B) (normalCharacter N theta B hNB),
      C.OrdinarySupportedAt F b Y.val → Y = X)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (hfield : X.val.field = ⊥) :
    ∃ U : CharacterExtensions N theta, U.val.field = ⊥ ∧
      ∀ x : B, U.val (x : A) = X.val x := by
  have hreal : ∀ x : B, star (X.val x) = X.val x := by
    intro x
    have hx : X.val x ∈ (⊥ : IntermediateField ℚ ℂ) := hfield ▸ mem_characterField X.val x
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hx
    rw [← hr]
    simp
  have hi := principal_extension_invariant C F N B hNB theta hSerre b hb X hX hunique hinv
  obtain ⟨W, _, hW, _⟩ := unique_real_extension B X.val hodd hBA hi hreal
  let U : CharacterExtensions N theta := ⟨W.val, by
    intro n
    let m : N.subgroupOf B := ⟨⟨(n : A), hNB n.property⟩, n.property⟩
    calc
      W.val (n : A) = W.val ((m : B) : A) := rfl
      _ = X.val (m : B) := W.property (m : B)
      _ = normalCharacter N theta B hNB m := X.property m
      _ = theta n := by rw [normalCharacter_apply]; rfl⟩
  exact ⟨U, hW.trans hfield, fun x => W.property x⟩

#check principal_extension_invariant
#check exists_rational_extension

end Feit.PrincipalBlockOddExtensionR30
