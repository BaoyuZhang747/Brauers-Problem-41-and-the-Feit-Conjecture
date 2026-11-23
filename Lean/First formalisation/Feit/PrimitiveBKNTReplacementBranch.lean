import Feit.LadischCliffordRestriction
import Feit.InducedConstituentPresentation
import Feit.LadischBKNTInvariance
import Feit.PrimitiveBKNTOriginalReturn

/-!
# The BKNT branch from the actual replacement data

The branch starts with the replacement character and its literal homogeneous
restriction. It constructs the Clifford/Mackey correspondents internally,
derives positive multiplicity, invariance under the actual center centralizer,
and occurrence in the ambient character, and then applies the reviewed BKNT
input and the proved original-group return.

No correspondent packet, invariant correspondent, occurrence condition, or
proper-subgroup field conclusion is assumed. The published Clifford and BKNT
inputs and the actual chief-factor transitivity remain explicit hypotheses.
-/

noncomputable section

namespace Feit.LadischReplacement.Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η) (L : Subgroup A) [L.Normal]

attribute [local instance] normal_V

/-- The correspondent on the actual intersection is V-invariant: cancel
its positive homogeneous multiplicity in the class function of `xi`. -/
theorem CliffordRestrictionResult.tauOne_V_invariant
    {hZL : Z ≤ L} {Ξ : OrdinaryIrreducibleCharacter A}
    {τ : OrdinaryIrreducibleCharacter L} {v : ℕ}
    (R : D.CliffordRestrictionResult L hZL Ξ τ v)
    (g : D.V) (k : D.chiefGroup L) :
    R.tauOne.character (conjugationAction (D.chiefGroup L) (g : A) k) =
      R.tauOne.character k := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (R.multiplicity_pos D L).ne' : (v : ℂ) ≠ 0)
  rw [← R.homogeneous, ← R.homogeneous]
  change R.xi.character
    (g * Subgroup.inclusion (show D.chiefGroup L ≤ D.V from inf_le_right) k * g⁻¹) = _
  exact R.xi.character_conj _ g

end Feit.LadischReplacement.Data

namespace Feit.PrimitiveBKNTReplacementBranch

variable {G A S : Type} [Group G] [Finite G] [Group A] [Finite A]
  [Group S] [Finite S] [IsSimpleGroup S]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data Z₀ η₀ Z η)
  (L : Subgroup A) [L.Normal]

attribute [local instance] LadischReplacement.Data.normal_V

/-- Construct the correspondents and discharge all their BKNT character
hypotheses before returning an equal-field character in a proper subgroup
of the original group. The exact positive multiplicity is derived internally. -/
theorem field_descent
    (hClifford : CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (hBKNT : BKNT.Theorem43Input S) (hna : ∃ x y : S, x * y ≠ y * x)
    (hZL : Z ≤ L) (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥)
    (d : ℕ) (hd : 0 < d)
    (e : D.chiefGroup L ⧸ Subgroup.center (D.chiefGroup L) ≃* (Fin d → S))
    (htrans : BKNT.CentralizerTransitive (D.chiefGroup L) d e)
    (Ξ : OrdinaryIrreducibleCharacter A) (τ : OrdinaryIrreducibleCharacter L) (v : ℕ)
    (hΞη : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ))
    (hres : ∀ l : L, Ξ.character (l : A) = (v : ℂ) * τ.character l)
    (χ : OrdinaryIrreducibleCharacter G) (hχΞ : χ.field = Ξ.field) :
    ∃ J : Subgroup G, J < ⊤ ∧ ∃ ψ : OrdinaryIrreducibleCharacter J, χ.field = ψ.field := by
  obtain ⟨R⟩ := D.exists_cliffordRestriction L hZL hClifford Ξ τ v hΞη hres
  have hinv : BKNT.CentralizerInvariant (D.chiefGroup L) (Irr.ofOrdinary R.tauOne) :=
    D.bknt_ordinaryInvariant_of_V_invariant L hZL hcenter R.tauOne
      (R.tauOne_V_invariant D L)
  have hΞτ : Irr.LiesAbove (D.chiefGroup L).subtype
      (Irr.ofOrdinary R.tauOne) (Irr.ofOrdinary Ξ) :=
    liesAbove_of_induced_presentation_homogeneous_restriction
      (D.chiefGroup L) L (D.V.subgroupOf L) (D.cliffordIntersectionEquiv L)
      (fun _ => rfl) R.tauOne τ R.tauOne_induced (Irr.ofOrdinary Ξ)
      v (R.multiplicity_pos D L) hres
  exact PrimitiveBKNTOriginalReturn.field_descent D L hBKNT hna hZL hcenter
    d hd e htrans R.tauOne hinv Ξ hΞη hΞτ χ hχΞ

end Feit.PrimitiveBKNTReplacementBranch
