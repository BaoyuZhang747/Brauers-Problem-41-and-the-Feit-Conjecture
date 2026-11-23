import Feit.CoverTwoG24FixedOriginalR37
import Lean

/-! Field-fixed upper and lower characters on the actual nonsplit ambient
group. All geometry is supplied by the original subgroup construction;
the centralizer scalar and coefficient returns are derived here. -/
noncomputable section
namespace Feit.TitsFieldFixedPairR37

theorem exists_same_pair
    {E : Type*} [Group E] [Finite E] (T H : Subgroup E) [T.Normal]
    (rho : OrdinaryIrreducibleCharacter T) (X : OrdinaryIrreducibleCharacter E)
    (hX : ∀ t : T, X.character t.val = rho.character t)
    (Y : H →* ℂˣ) (alpha : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (hY : ∀ m : (T ⊓ H : Subgroup E),
      (Y ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m)
    (hC : Subgroup.centralizer (T : Set E) = ⊥)
    (hcover : T ⊔ H = ⊤) (hproper : T ⊓ H < T)
    (hfield : X.field ≤ alpha.field)
    (hYfield : characterField (fun h => (Y h : ℂ)) ≤ alpha.field)
    (hB : BrauerRealisationInput E) :
    ∃ P : CyclotomicMatchedPairData T H rho (conjugationImage T),
      P.alpha = alpha ∧ P.lowerDimension = 1 ∧
      (∀ g : E, (P.upper.character g : ℂ) = X.character g) ∧
      (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) := by
  let geo : MatchedPairGeometry T H := {
    normal := inferInstance
    centralizer_le := by rw [hC]; exact bot_le
    factor := by
      intro g
      have hg : g ∈ T ⊔ H := by rw [hcover]; trivial
      obtain ⟨t, ht, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hg
      exact ⟨⟨t, ht⟩, ⟨h, hh⟩, he.symm⟩
    lower_proper := hproper }
  have hscalar (c : Subgroup.centralizer (T : Set E)) :
      X.character c.val / (X.degree : ℂ) =
        (Y ⟨c.val, geo.centralizer_le c.property⟩ : ℂ) := by
    have hc : c.val = 1 := by
      have hm : c.val ∈ (⊥ : Subgroup E) := by rw [← hC]; exact c.property
      simpa only [Subgroup.mem_bot] using hm
    have hch : (⟨c.val, geo.centralizer_le c.property⟩ : H) = 1 :=
      Subtype.ext hc
    rw [hch, hc, map_one, Units.val_one, X.character_one]
    exact div_self (by exact_mod_cast (ne_of_gt X.degree_pos))
  have hfixed (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hsigma : FixesFieldInCyclotomicClosure alpha.field sigma) :
      LinearCharacterGalois.coefficient sigma Y = Y := by
    apply MonoidHom.ext
    intro h
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have hf := hsigma (LinearCharacterGalois.closure Y h) (by
      rw [LinearCharacterGalois.closure_coe]
      exact hYfield (mem_characterField _ h))
    rw [hf, LinearCharacterGalois.closure_coe]
  run_tac
    let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24FixedOriginalR37
      `Feit.CoverTwoG24FixedOriginalR37.same_line_matched
    unless declaration ==
        "_private.Feit.CoverTwoG24FixedOriginalR37.0.Feit.CoverTwoG24FixedOriginalR37.same_line_matched".toName do
      throwError "Unexpected retained same_line_matched private identifier"
    unless (← Lean.getEnv).contains declaration do
      throwError "Retained same_line_matched declaration is unavailable"
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      exact $(Lean.mkIdent declaration) $(Lean.mkIdent `T) $(Lean.mkIdent `H)
        $(Lean.mkIdent `rho) $(Lean.mkIdent `X) $(Lean.mkIdent `hX)
        $(Lean.mkIdent `Y) $(Lean.mkIdent `alpha) $(Lean.mkIdent `hY)
        $(Lean.mkIdent `geo) $(Lean.mkIdent `hscalar) $(Lean.mkIdent `hfield)
        $(Lean.mkIdent `hfixed) $(Lean.mkIdent `hB)))

end Feit.TitsFieldFixedPairR37
