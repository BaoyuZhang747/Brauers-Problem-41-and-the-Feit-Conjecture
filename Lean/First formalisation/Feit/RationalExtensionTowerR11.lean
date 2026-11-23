import Feit.OddDualityTheorem
import Feit.CharacterExtensionRestriction

/-! Rational extension through an odd cyclic middle quotient, and detection
on actual subgroups with quotient exponent at most two. The only published
realization input is on the actual middle group. -/
noncomputable section
namespace Feit.RationalExtensionTowerR11
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N)

/-- All extensions are rational when the quotient has exponent at most two
and one actual rational extension exists. No division by character values. -/
theorem rational_of_square_quotient
    (hsquare : ∀ q : A ⧸ N, q ^ 2 = 1)
    (X Y : CharacterExtensions N theta) (hY : Y.val.field = ⊥) :
    X.val.field = ⊥ := by
  obtain ⟨ell, hell, _⟩ := existsUnique_twist N theta Y X
  apply le_antisymm _ bot_le
  apply characterField_le_iff.mpr
  intro a
  have hline : (ell (QuotientGroup.mk' N a) : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ))
      (show ell (QuotientGroup.mk' N a) ^ 2 = 1 by
        rw [← map_pow, hsquare, map_one])
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h
  have hrat : (ell (QuotientGroup.mk' N a) : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
    rcases sq_eq_one_iff.mp hline with h | h
    · rw [h]; exact IntermediateField.one_mem _
    · rw [h]; exact IntermediateField.neg_mem _ (IntermediateField.one_mem _)
  have hYa : Y a ∈ (⊥ : IntermediateField ℚ ℂ) :=
    hY ▸ mem_characterField (Y.val : A → ℂ) a
  rw [← hell, CharacterExtensions.smul_apply]
  exact IntermediateField.mul_mem _ hrat hYa

variable (B : Subgroup A) [B.Normal] (hNB : N ≤ B)

include hNB in
/-- The middle extension and its ambient invariance are constructed from
odd cyclicity and uniqueness, then extended across the actual cyclic quotient. -/
theorem exists_extension_rational_on_middle
    [IsCyclic (B ⧸ N.subgroupOf B)] [IsCyclic (A ⧸ B)]
    (hodd : Odd (Nat.card (B ⧸ N.subgroupOf B)))
    (hB : BrauerRealisationInput B) (hrat : theta.field = ⊥)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n) :
    ∃ X : CharacterExtensions N theta,
      ∀ b : B, X (b : A) ∈ (⊥ : IntermediateField ℚ ℂ) := by
  let thetaB := normalCharacter N theta B hNB
  have hinvB (b : B) (n : N.subgroupOf B) :
      thetaB (conjugationAction (N.subgroupOf B) b n) = thetaB n := by
    change normalCharacter N theta B hNB _ = normalCharacter N theta B hNB _
    rw [normalCharacter_apply, normalCharacter_apply]
    exact hinv (b : A) (Subgroup.subgroupOfEquivOfLe hNB n)
  have hreal (n : N.subgroupOf B) : star (thetaB n) = thetaB n := by
    change star (normalCharacter N theta B hNB n) = _
    rw [normalCharacter_apply]
    have hn : theta (Subgroup.subgroupOfEquivOfLe hNB n) ∈
        (⊥ : IntermediateField ℚ ℂ) :=
      hrat ▸ mem_characterField (theta : N → ℂ) _
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hn
    rw [← hq]
    simp
  obtain ⟨alpha, halphaReal, halphaField, hunique⟩ :=
    unique_real_extension (N.subgroupOf B) thetaB hodd hB hinvB hreal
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
  refine ⟨X, fun b => ?_⟩
  have hf : alpha.val.field = ⊥ := by
    simpa only [thetaB, normalCharacter_field, hrat] using halphaField
  change Z.val (b : A) ∈ (⊥ : IntermediateField ℚ ℂ)
  rw [Z.property b]
  exact hf ▸ mem_characterField (alpha.val : B → ℂ) b

include hNB in
/-- The original local order-two data, transported to actual overgroups of N,
combine with the constructed odd middle extension to give rationality everywhere. -/
theorem exists_rational_extension_of_local
    [IsCyclic (B ⧸ N.subgroupOf B)] [IsCyclic (A ⧸ B)]
    (hodd : Odd (Nat.card (B ⧸ N.subgroupOf B)))
    (hB : BrauerRealisationInput B) (hrat : theta.field = ⊥)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (hlocal : ∀ a : A, a ∉ B → ∃ (C : Subgroup A) (hNC : N ≤ C),
      a ∈ C ∧ (∀ q : C ⧸ N.subgroupOf C, q ^ 2 = 1) ∧
      ∃ Y : CharacterExtensions (N.subgroupOf C) (normalCharacter N theta C hNC),
        Y.val.field = ⊥) :
    ∃ X : CharacterExtensions N theta, X.val.field = ⊥ := by
  obtain ⟨X, hX⟩ := exists_extension_rational_on_middle N theta B hNB hodd hB hrat hinv
  refine ⟨X, le_antisymm (characterField_le_iff.mpr ?_) bot_le⟩
  intro a
  by_cases ha : a ∈ B
  · exact hX ⟨a, ha⟩
  · obtain ⟨C, hNC, haC, hsquare, Y, hY⟩ := hlocal a ha
    have hf := rational_of_square_quotient (N.subgroupOf C)
      (normalCharacter N theta C hNC) hsquare (restriction N theta C hNC X) Y hY
    have hv : (restriction N theta C hNC X) ⟨a, haC⟩ ∈
        (⊥ : IntermediateField ℚ ℂ) :=
      hf ▸ mem_characterField ((restriction N theta C hNC X).val : C → ℂ) ⟨a, haC⟩
    simpa only [restriction_apply] using hv

end Feit.RationalExtensionTowerR11
