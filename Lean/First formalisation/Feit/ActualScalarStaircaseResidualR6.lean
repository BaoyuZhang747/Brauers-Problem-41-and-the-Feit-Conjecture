import Feit.ActualScalarStaircaseClassificationR6
import Feit.ScalarLabelGraphOrbitQuotientR6
import Feit.ScalarLabelGraphProperR6

/-! Actual residual alternatives for an original staircase label.
For each genuine corrected graph action on its weighted support, derive the
literal uniform family, an exchanged pair in the ACTUAL scalar-orbit quotient
with a proper original weight centralizer, or the literal unequal family.
No support representative, one-orbit, fixed-coset or family-form premise is
supplied. The no-graph case and rational proper-Levi descent remain separate.
Source: typea_assembly.tex22--63. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarStaircaseResidualR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2
open ScalarLabelProjectiveCentralizerR6 ScalarLabelGraphOrbitQuotientR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem residual_alternatives (lam : ScalarLabels L phi d n) (hn : 0<n)
    (hstairs : ∀o,∃a,lam.val o=staircase a) (z : Lˣ)
    (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x) :
    (∃ c : Lˣ, c∈support (weight L phi d n lam) ∧
      (∀x∈support (weight L phi d n lam),c⁻¹*x∈stabilizer (weight L phi d n lam)) ∧
      (Nat.card (stabilizer (weight L phi d n lam))=1 ∨
        2≤Nat.card (stabilizer (weight L phi d n lam))) ∧
      ∃ a : ℕ, 0<a ∧
        pointLabel L phi d n lam=(fun x => if x∈OrdinaryUniformRootCosetR6.coset
          (Nat.card (stabilizer (weight L phi d n lam))) c then staircase a else ⊥) ∧
        OrdinaryUniformRootCosetR6.Stable phi (Nat.card (stabilizer (weight L phi d n lam))) c ∧
        n=Nat.card (stabilizer (weight L phi d n lam))*(a*(a+1)/2)) ∨
    (∃ c : Lˣ, c∈support (weight L phi d n lam) ∧
      c⁻¹*(z*c⁻¹)∉stabilizer (weight L phi d n lam) ∧
      ∃ y : Orbit L phi d n lam,
        graph L phi d n lam z hgraph y≠y ∧
        graph L phi d n lam z hgraph (graph L phi d n lam z hgraph y)=y ∧
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
          (ScalarLabelGraphCocharacterR6.sourceWeights L phi d n lam z c) L≠⊤) ∨
    (∃ c e : Lˣ, c∈support (weight L phi d n lam) ∧
      e∈support (weight L phi d n lam) ∧ c⁻¹*e∉stabilizer (weight L phi d n lam) ∧
      (∀x∈support (weight L phi d n lam),graphFixed (stabilizer (weight L phi d n lam)) z x) ∧
      ∃ c0 : Lˣ, ∃ a b : ℕ, 0<b ∧ b<a ∧
        pointLabel L phi d n lam=FiniteSourceTwoColourTorusR6.scalarColour
          (Nat.card (stabilizer (weight L phi d n lam))) c0 a b ∧
        OrdinaryUniformRootCosetR6.Stable phi (Nat.card (stabilizer (weight L phi d n lam))) c0 ∧
        n=Nat.card (stabilizer (weight L phi d n lam))*(a*(a+1)/2+b*(b+1)/2)) := by
  obtain ⟨c,hc⟩ := support_nonempty L phi d n lam hn
  by_cases horbit : ∀x∈support (weight L phi d n lam),c⁻¹*x∈stabilizer (weight L phi d n lam)
  · have hk := stabilizer_order_pos L phi d n lam hn
    exact Or.inl ⟨c,hc,horbit,by omega,
      ActualScalarStaircaseClassificationR6.uniform_classification L phi d n lam hn hstairs c hc horbit⟩
  · obtain ⟨e,he,hne⟩ : ∃e,e∈support (weight L phi d n lam) ∧
        c⁻¹*e∉stabilizer (weight L phi d n lam) := by
      obtain ⟨e,he⟩ := not_forall.mp horbit
      exact ⟨e,Classical.not_imp.mp he⟩
    by_cases hfixed : ∀x∈support (weight L phi d n lam),
        graphFixed (stabilizer (weight L phi d n lam)) z x
    · exact Or.inr (Or.inr ⟨c,e,hc,he,hne,hfixed,
        ActualScalarStaircaseClassificationR6.unequal_classification L phi d n lam hn hstairs z c e hc he hne hfixed⟩)
    · obtain ⟨a,ha,hna⟩ : ∃a,a∈support (weight L phi d n lam) ∧
          ¬graphFixed (stabilizer (weight L phi d n lam)) z a := by
        obtain ⟨a,ha⟩ := not_forall.mp hfixed
        exact ⟨a,Classical.not_imp.mp ha⟩
      obtain ⟨i,hi⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam a ha
      refine Or.inr (Or.inl ⟨a,ha,hna,orbitClass L phi d n lam i,?_,
        graph_involutive L phi d n lam z hgraph _,
        ScalarLabelGraphProperR6.centralizer_ne_top L phi d n lam z a hgraph ha hna⟩)
      intro hh
      have hh' := (graph_fixed_class_iff L phi d n lam z hgraph i).mp hh
      rw [hi] at hh'
      exact hna hh'

end Feit.ActualScalarStaircaseResidualR6
