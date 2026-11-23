import Feit.BKNTPrimitiveInputs
import Feit.LadischCommonConstituent
import Feit.LadischSubgroupReturn

/-!
# Returning the published BKNT subgroup through the replacement

The common constituent supplied by BKNT is on the actual ambient center of
the chief group. Equality with the replacement subgroup C transports that
same constituent. The proved Ladisch common-constituent lemma then supplies
the same eta needed for the inverse correspondence. The final subgroup and
ordinary character lie in the original group and retain exact field equality.
-/

noncomputable section
namespace Feit.BKNTReplacementReturn

variable {A : Type} [Group A] [Finite A]

private theorem common_of_subgroup_eq
    (E C H : Subgroup A) (he : E = C) (hEH : E ≤ H) (hCH : C ≤ H)
    (Ξ : Irr A) (Ψ : Irr H)
    (h : ∃ δ : Irr E, Irr.LiesAbove E.subtype δ Ξ ∧
      Irr.LiesAbove (Subgroup.inclusion hEH) δ Ψ) :
    ∃ δ : Irr C, Irr.LiesAbove C.subtype δ Ξ ∧
      Irr.LiesAbove (Subgroup.inclusion hCH) δ Ψ := by
  subst C
  exact h

variable {G : Type} [Group G] [Finite G]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data Z₀ η₀ Z η)

/-- The precise BKNT output yields a proper subgroup in the original group,
once its group-theoretic containment of Z is established. Neither occurrence
above eta nor the returned ordinary character is supplied as an input. -/
theorem return_reduction
    (K : Subgroup A) (hcenter : BKNT.ambientCenter K = D.C)
    (Ξ : OrdinaryIrreducibleCharacter A)
    (hΞ : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ))
    (R : BKNT.Theorem43Reduction K (Irr.ofOrdinary Ξ))
    (hZH : Z ≤ Subgroup.normalizer (R.subgroup : Set A))
    (χ : OrdinaryIrreducibleCharacter G) (hχΞ : χ.field = Ξ.field) :
    ∃ J : Subgroup G, J < ⊤ ∧
      J.index = (Subgroup.normalizer (R.subgroup : Set A)).index ∧
      ∃ ψ : OrdinaryIrreducibleCharacter J, χ.field = ψ.field := by
  let H := Subgroup.normalizer (R.subgroup : Set A)
  have hc : ∃ δ : Irr D.C, Irr.LiesAbove D.C.subtype δ (Irr.ofOrdinary Ξ) ∧
      Irr.LiesAbove (Subgroup.inclusion (D.C_le_Z.trans hZH)) δ R.character :=
    common_of_subgroup_eq (BKNT.ambientCenter K) D.C H hcenter
      (R.center_le.trans Subgroup.le_normalizer) (D.C_le_Z.trans hZH)
      (Irr.ofOrdinary Ξ) R.character R.common
  have hη := D.common_constituent_liesAbove_eta (Irr.ofOrdinary Ξ) hΞ H hZH R.character hc
  have hη' : Irr.LiesAbove (Subgroup.inclusion hZH) (Irr.ofOrdinary η)
      (Irr.ofOrdinary R.character.realization) := by
    simpa only [Irr.ofOrdinary_realization] using hη
  obtain ⟨ψ, _, hψ⟩ := D.return_character H hZH R.character.realization hη'
  refine ⟨D.returnSubgroup H, D.returnSubgroup_proper H hZH
    (lt_top_iff_ne_top.mpr R.normalizer_proper), D.returnSubgroup_index H hZH, ψ, ?_⟩
  have hf : Ξ.field = R.character.realization.field :=
    R.field_eq.trans (Irr.realization_field R.character).symm
  exact hχΞ.trans (hf.trans hψ.symm)

end Feit.BKNTReplacementReturn
