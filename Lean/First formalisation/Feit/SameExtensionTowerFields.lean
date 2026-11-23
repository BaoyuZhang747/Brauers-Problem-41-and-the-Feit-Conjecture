import Feit.SameExtensionRestrictionFields

/-! The two normal levels N <= L <= A in `exc:abelian-two-detector`.
The upper bound uses the rational character alpha on L, while involution
restrictions extend rho on N. Forgetting the intermediate level preserves
the literal same upper Irr A; no extension is reselected. -/

noncomputable section
namespace Feit.CharacterExtensions
open NumberField
open scoped IsMulCommutative

variable {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (ρ : Irr N)
    (L : Subgroup A) [L.Normal] (hNL : N ≤ L)
    (α : CharacterExtensions (N.subgroupOf L) (normalCharacter N ρ L hNL))
    (X : CharacterExtensions L α.val)

/-- Forget the middle normal level by composing the two actual character
restriction identities. The upper character is definitionally X.val. -/
def towerExtension : CharacterExtensions N ρ :=
  ⟨X.val, fun n => by
    let nL : L := ⟨(n : A), hNL n.property⟩
    let nNL : N.subgroupOf L := ⟨nL, n.property⟩
    have hx := X.property nL
    have ha := α.property nNL
    rw [normalCharacter_apply] at ha
    exact hx.trans ha⟩

@[simp] theorem towerExtension_val : (towerExtension N ρ L hNL α X).val = X.val := rfl

theorem bottom_rational_of_middle_rational (hrational : α.val.field = ⊥) : ρ.field = ⊥ := by
  apply le_bot_iff.mp
  have h := field_le (N.subgroupOf L) (normalCharacter N ρ L hNL) α
  rwa [normalCharacter_field, hrational] at h

/-- The full source-shaped simultaneous field conclusion for the same X,
once its detector unramifiedness has been established. The upper quotient
A/L is an abelian 2-group; no such assumption is made on A/N. -/
theorem simultaneous_tower_fields [IsMulCommutative (A ⧸ L)]
    (hrational : α.val.field = ⊥) (hA : BrauerRealisationInput A)
    (hQ : IsPGroup 2 (A ⧸ L))
    (hB : ∀ t : A, BrauerRealisationInput (N ⊔ Subgroup.zpowers t : Subgroup A))
    {r : ℕ} (hr : 0 < r)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1) :
    X.val.field ≤ cyclotomicField (4 * Nat.card (A ⧸ L) * r) ∧
      ∀ t : A, t ^ 2 = 1 →
        (restriction N ρ (N ⊔ Subgroup.zpowers t) le_sup_left
          (towerExtension N ρ L hNL α X)).val.field ≤ cyclotomicField (8 * r) := by
  refine ⟨(AbelianTwoExtensionConductor.field_and_conductor
    L α.val X hrational hA hQ hr he).1, ?_⟩
  intro t ht
  exact involution_restriction_field N ρ (towerExtension N ρ L hNL α X)
    (bottom_rational_of_middle_rational N ρ L hNL α hrational) t ht (hB t) hr he

end Feit.CharacterExtensions
