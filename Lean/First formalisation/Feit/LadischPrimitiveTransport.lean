import Feit.LadischForwardTransport
import Feit.PrimitiveConstituentTower

/-!
# The invariant intermediate character in the primitive replacement

Normality is transported through actual quotient maps. Invariance of the
replacement intermediate character follows by cancelling the unchanged
positive multiplicity in the ambient character's class-function identity.
-/

noncomputable section
namespace Feit.LadischReplacement

open NormalInductionCriterion

section Invariance

variable {B : Type} [Group B] (L : Subgroup B) [L.Normal]

theorem invariant_of_positive_homogeneous_restriction
    (Ξ : OrdinaryIrreducibleCharacter B) (τ : OrdinaryIrreducibleCharacter L)
    (v : ℕ) (hv : 0 < v)
    (hres : ∀ l : L, Ξ.character (l : B) = (v : ℂ) * τ.character l) :
    IsInvariant L τ := by
  intro g l
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hv.ne' : (v : ℂ) ≠ 0)
  rw [← hres, ← hres]
  change Ξ.character (g⁻¹ * (l : B) * g) = Ξ.character (l : B)
  simpa only [inv_inv] using Ξ.character_conj (l : B) g⁻¹

end Invariance

namespace Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η)

instance forwardSubgroup_normal (L : Subgroup G) [L.Normal] :
    (D.forwardSubgroup L).Normal := by
  unfold forwardSubgroup preimage originalQuotient
  let := Subgroup.Normal.map (inferInstance : L.Normal)
    (QuotientGroup.mk' Z₀) (QuotientGroup.mk'_surjective Z₀)
  infer_instance

theorem forwardCharacter_invariant
    (L : Subgroup G) [L.Normal] (hZL : Z₀ ≤ L)
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Irr.LiesAbove Z₀.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ))
    (τ : OrdinaryIrreducibleCharacter L)
    (hτ : Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ))
    (v : ℕ) (hv : 0 < v)
    (hres : ∀ l : L, χ.character (l : G) = (v : ℂ) * τ.character l) :
    IsInvariant (D.forwardSubgroup L) (D.forwardCharacter L hZL τ hτ) :=
  invariant_of_positive_homogeneous_restriction (D.forwardSubgroup L)
    (D.forwardAmbientCharacter χ hχ) (D.forwardCharacter L hZL τ hτ) v hv
    (D.forward_homogeneous_restriction L hZL χ hχ τ hτ v hres)

/-- Actual ordinary characters on A and its corresponding normal subgroup,
with the two exact individual fields, the same eta constituent and original v. -/
theorem exists_replacement_characters
    (L : Subgroup G) [L.Normal] (hZL : Z₀ ≤ L)
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Irr.LiesAbove Z₀.subtype (Irr.ofOrdinary η₀) (Irr.ofOrdinary χ))
    (τ₀ : OrdinaryIrreducibleCharacter L)
    (hτ : Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η₀) (Irr.ofOrdinary τ₀))
    (v : ℕ) (hv : 0 < v)
    (hres : ∀ l : L, χ.character (l : G) = (v : ℂ) * τ₀.character l) :
    ∃ Ξ : OrdinaryIrreducibleCharacter A,
      ∃ τ : OrdinaryIrreducibleCharacter (D.forwardSubgroup L),
        Ξ.field = χ.field ∧ τ.field = τ₀.field ∧
        Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ) ∧
        Irr.LiesAbove (Subgroup.inclusion (D.le_forwardSubgroup L))
          (Irr.ofOrdinary η) (Irr.ofOrdinary τ) ∧
        (∀ l : D.forwardSubgroup L, Ξ.character (l : A) = (v : ℂ) * τ.character l) ∧
        IsInvariant (D.forwardSubgroup L) τ :=
  ⟨D.forwardAmbientCharacter χ hχ, D.forwardCharacter L hZL τ₀ hτ,
    D.forwardAmbientCharacter_field χ hχ, D.forwardCharacter_field L hZL τ₀ hτ,
    D.forwardAmbientCharacter_above χ hχ, D.forwardCharacter_above L hZL τ₀ hτ,
    D.forward_homogeneous_restriction L hZL χ hχ τ₀ hτ v hres,
    D.forwardCharacter_invariant L hZL χ hχ τ₀ hτ v hv hres⟩

end Data
end Feit.LadischReplacement
