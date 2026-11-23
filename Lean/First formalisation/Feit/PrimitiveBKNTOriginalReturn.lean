import Feit.BKNTReplacementReturn
import Feit.LadischBKNTNormalizer

/-!
# The BKNT branch returns an equal field in the original group

The reviewed pointwise Theorem 4.3 supplies its actual subgroup and common
center constituent. The replacement commutator geometry derives that its
normalizer contains Z. The checked common-constituent and inverse replacement
arguments then give a proper subgroup of the original group with exactly
the original character field.
-/

noncomputable section
namespace Feit.PrimitiveBKNTOriginalReturn

variable {G A S : Type} [Group G] [Finite G] [Group A] [Finite A]
  [Group S] [Finite S] [IsSimpleGroup S]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data Z₀ η₀ Z η)
  (L : Subgroup A) [L.Normal]

attribute [local instance] LadischReplacement.Data.normal_V

/-- This branch uses only the precise published theorem certificate. Its
subgroup, normalizer containment, eta membership and original-group return
are all obtained internally from that certificate and the stated geometry. -/
theorem field_descent
    (hBKNT : BKNT.Theorem43Input S) (hna : ∃ x y : S, x * y ≠ y * x)
    (hZL : Z ≤ L) (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥)
    (d : ℕ) (hd : 0 < d)
    (e : D.chiefGroup L ⧸ Subgroup.center (D.chiefGroup L) ≃* (Fin d → S))
    (htrans : BKNT.CentralizerTransitive (D.chiefGroup L) d e)
    (τ : OrdinaryIrreducibleCharacter (D.chiefGroup L))
    (hinv : BKNT.CentralizerInvariant (D.chiefGroup L) (Irr.ofOrdinary τ))
    (Ξ : OrdinaryIrreducibleCharacter A)
    (hΞη : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ))
    (hΞτ : Irr.LiesAbove (D.chiefGroup L).subtype (Irr.ofOrdinary τ) (Irr.ofOrdinary Ξ))
    (χ : OrdinaryIrreducibleCharacter G) (hχΞ : χ.field = Ξ.field) :
    ∃ J : Subgroup G, J < ⊤ ∧ ∃ ψ : OrdinaryIrreducibleCharacter J, χ.field = ψ.field := by
  obtain ⟨R⟩ := hBKNT hna A (D.chiefGroup L) d hd e htrans (Irr.ofOrdinary τ)
    hinv (Irr.ofOrdinary Ξ) hΞτ
  obtain ⟨J, hJ, _, ψ, hf⟩ := BKNTReplacementReturn.return_reduction D
    (D.chiefGroup L) (D.bknt_ambientCenter_eq L hZL hcenter) Ξ hΞη R
    (D.bknt_normalizer_contains_Z L hZL hcenter R) χ hχΞ
  exact ⟨J, hJ, ψ, hf⟩

end Feit.PrimitiveBKNTOriginalReturn
