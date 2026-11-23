import Feit.E7OddConnectedInvolutionSeriesR39

/-! Attach a prescribed normal character to its original A1D6 series label.
The retained original_series theorem constructs the restriction/inflation
bijection. Its surjectivity and the same actual pi identify the prescribed
trace before the principal/D4 label split. No series cardinality, matched pair,
HC population or family-source conclusion is supplied as a premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrescribedSeriesRoutingR55
open E7OddConnectedInvolutionSeriesR39

variable {D N : Type} [Group D] [Group N] [Finite D] [Finite N]
  (S : Subgroup D) [S.Normal]
  (ED EZ : Set (Irr D)) (epsilon : D ⧸ S →* ℂˣ)
  (hindex : Nat.card (D ⧸ S) = 2) (hne : epsilon ≠ 1)
  (hdisjoint : Disjoint ED EZ)
  (htwist : ∀ chi ∈ ED, chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ EZ)
  (pi : N →* S) (hpi : Function.Surjective pi) (EN : Set (Irr N))
  (labelsD : SeriesLabels ≃ ED) (labelsN : SeriesLabels ≃ EN)
  (hSFTV : ∀ chi ∈ ED, ∀ theta : Irr N,
    Irr.LiesAbove (S.subtype.comp pi) theta chi → theta ∈ EN)

include hindex hne hdisjoint htwist labelsD labelsN hSFTV in
/- The chosen original chi has exactly the prescribed trace, not merely the
same abstract label or a separately selected restriction model. -/
theorem prescribed_trace_lift (rho : OrdinaryIrreducibleCharacter S)
    (hmember : Irr.ofOrdinary (rho.pullback pi hpi) ∈ EN) :
    ∃ chi : ED, ∀ s : S, chi.val (s : D) = rho.character s := by
  obtain ⟨_, lift, hbij, hactual, _⟩ := original_series
    S ED EZ epsilon hindex hne hdisjoint htwist pi hpi pi.ker rfl EN
    labelsD labelsN hSFTV
  obtain ⟨chi, hchi⟩ := hbij.surjective
    (⟨Irr.ofOrdinary (rho.pullback pi hpi), hmember⟩ : EN)
  obtain ⟨rho', hrestrict, hinflate⟩ := hactual chi
  refine ⟨chi, ?_⟩
  intro s
  obtain ⟨n, hn⟩ := hpi s
  have he := congrArg (fun theta : Irr N => theta n)
    (hinflate.symm.trans (congrArg Subtype.val hchi))
  change rho'.character (pi n) = rho.character (pi n) at he
  rw [hn] at he
  exact (congrFun hrestrict s).symm.trans he

include hindex hne hdisjoint htwist labelsN hSFTV in
/- Only the retained literal label sum is split. Its interpretation as the
two original HC branches remains an explicit population obligation. -/
theorem prescribed_series_routes (rho : OrdinaryIrreducibleCharacter S)
    (hmember : Irr.ofOrdinary (rho.pullback pi hpi) ∈ EN) :
    ∃ a : Fin 2,
      (∃ l : D6PrincipalLabels, ∀ s : S,
        (labelsD (a, Sum.inl l)).val (s : D) = rho.character s) ∨
      (∃ l : B2Labels, ∀ s : S,
        (labelsD (a, Sum.inr l)).val (s : D) = rho.character s) := by
  obtain ⟨chi, hchi⟩ := prescribed_trace_lift
    S ED EZ epsilon hindex hne hdisjoint htwist pi hpi EN
    labelsD labelsN hSFTV rho hmember
  let lab := labelsD.symm chi
  have ht : ∀ s : S, (labelsD lab).val (s : D) = rho.character s := by
    simpa only [lab, Equiv.apply_symm_apply] using hchi
  rcases lab with ⟨a, l | l⟩
  · exact ⟨a, Or.inl ⟨l, ht⟩⟩
  · exact ⟨a, Or.inr ⟨l, ht⟩⟩

include hindex hne hdisjoint htwist hpi labelsN hSFTV in
/- For the prescribed original cover character, descent and the inflation
trace are constructed from the same actual series bijection. -/
theorem prescribed_cover_series_routes (chi0 : OrdinaryIrreducibleCharacter N)
    (hmember : Irr.ofOrdinary chi0 ∈ EN) :
    ∃ rho : OrdinaryIrreducibleCharacter S,
      (∀ n : N, chi0.character n = rho.character (pi n)) ∧
      ∃ a : Fin 2,
        (∃ l : D6PrincipalLabels, ∀ s : S,
          (labelsD (a, Sum.inl l)).val (s : D) = rho.character s) ∨
        (∃ l : B2Labels, ∀ s : S,
          (labelsD (a, Sum.inr l)).val (s : D) = rho.character s) := by
  obtain ⟨_, lift, hbij, hactual, _⟩ := original_series
    S ED EZ epsilon hindex hne hdisjoint htwist pi hpi pi.ker rfl EN
    labelsD labelsN hSFTV
  obtain ⟨chi, hchi⟩ := hbij.surjective (⟨Irr.ofOrdinary chi0, hmember⟩ : EN)
  obtain ⟨rho, hrestrict, hinflate⟩ := hactual chi
  refine ⟨rho, ?_, ?_⟩
  · intro n
    have he := congrArg (fun theta : Irr N => theta n)
      (hinflate.symm.trans (congrArg Subtype.val hchi))
    change rho.character (pi n) = chi0.character n at he
    exact he.symm
  · let lab := labelsD.symm chi
    have ht : ∀ s : S, (labelsD lab).val (s : D) = rho.character s := by
      intro s
      simpa only [lab, Equiv.apply_symm_apply, Function.comp_apply, Subgroup.subtype_apply] using
        (congrFun hrestrict s).symm
    rcases lab with ⟨a, l | l⟩
    · exact ⟨a, Or.inl ⟨l, ht⟩⟩
    · exact ⟨a, Or.inr ⟨l, ht⟩⟩

end Feit.E7A1D6PrescribedSeriesRoutingR55
