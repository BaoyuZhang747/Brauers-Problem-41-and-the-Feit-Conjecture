import Feit.ActualScalarStaircaseRanksR6

/-! Source-shaped finite-label staircase classification with the actual
total rank and Frobenius stability. The geometric one-orbit or two-orbit hypotheses
are still explicit; no quasi-isolation result is hidden in this statement. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarStaircaseClassificationR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem uniform_classification (lam : ScalarLabels L phi d n) (hn : 0<n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (c : Lˣ) (hc : c ∈ support (weight L phi d n lam))
    (horbit : ∀ x ∈ support (weight L phi d n lam),
      c⁻¹*x ∈ stabilizer (weight L phi d n lam)) :
    ∃ a, 0<a ∧
      pointLabel L phi d n lam=(fun x =>
        if x ∈ OrdinaryUniformRootCosetR6.coset
          (Nat.card (stabilizer (weight L phi d n lam))) c then staircase a else ⊥) ∧
      OrdinaryUniformRootCosetR6.Stable phi
        (Nat.card (stabilizer (weight L phi d n lam))) c ∧
      n=Nat.card (stabilizer (weight L phi d n lam))*(a*(a+1)/2) := by
  obtain ⟨a,ha,hlabel,hstable⟩ :=
    ActualScalarStaircaseFamiliesR6.uniform_family L phi d n lam hn hstairs c hc horbit
  refine ⟨a,ha,hlabel,hstable,?_⟩
  simpa only [StaircaseDimensionR3.staircase_card_eq] using
    ActualScalarStaircaseRanksR6.uniform_rank L phi d n lam hn c a ha hlabel

theorem unequal_classification (lam : ScalarLabels L phi d n) (hn : 0<n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (z c e : Lˣ) (hc : c ∈ support (weight L phi d n lam))
    (he : e ∈ support (weight L phi d n lam))
    (hne : c⁻¹*e ∉ stabilizer (weight L phi d n lam))
    (hgraph : ∀ x ∈ support (weight L phi d n lam),
      graphFixed (stabilizer (weight L phi d n lam)) z x) :
    ∃ c' : Lˣ, ∃ a b : ℕ, 0<b ∧ b<a ∧
      pointLabel L phi d n lam=FiniteSourceTwoColourTorusR6.scalarColour
        (Nat.card (stabilizer (weight L phi d n lam))) c' a b ∧
      OrdinaryUniformRootCosetR6.Stable phi
        (Nat.card (stabilizer (weight L phi d n lam))) c' ∧
      n=Nat.card (stabilizer (weight L phi d n lam))*(a*(a+1)/2+b*(b+1)/2) := by
  obtain ⟨c',a,b,hb,hba,hlabel,hstable⟩ :=
    ActualScalarStaircaseFamiliesR6.unequal_family L phi d n lam hn hstairs z c e hc he hne hgraph
  have hout : ∃ e' : Lˣ, e' ∈ support (weight L phi d n lam) ∧
      c'⁻¹*e' ∉ stabilizer (weight L phi d n lam) := by
    by_cases hcc : c'⁻¹*c ∈ stabilizer (weight L phi d n lam)
    · refine ⟨e,he,?_⟩
      intro hce
      apply hne
      have h := (stabilizer (weight L phi d n lam)).mul_mem
        ((stabilizer (weight L phi d n lam)).inv_mem hcc) hce
      simpa [mul_assoc] using h
    · exact ⟨c,hc,hcc⟩
  obtain ⟨e',he',hout'⟩ := hout
  have hnot : e' ∉ OrdinaryUniformRootCosetR6.coset
      (Nat.card (stabilizer (weight L phi d n lam))) c' := by
    intro h
    apply hout'
    rw [stabilizer_roots L phi d n lam hn]
    exact h
  have hlarge : e' ∈ OrdinaryUniformRootCosetR6.coset
      (2*Nat.card (stabilizer (weight L phi d n lam))) c' := by
    by_contra h
    apply he'
    change (pointLabel L phi d n lam e').card=0
    simp only [hlabel,FiniteSourceTwoColourTorusR6.scalarColour,if_neg hnot,if_neg h]
    rfl
  refine ⟨c',a,b,hb,hba,hlabel,hstable,?_⟩
  simpa only [StaircaseDimensionR3.staircase_card_eq] using
    ActualScalarStaircaseRanksR6.unequal_rank L phi d n lam hn c' e' a b
      (lt_trans hb hba) hb hlarge hnot hlabel

end Feit.ActualScalarStaircaseClassificationR6
