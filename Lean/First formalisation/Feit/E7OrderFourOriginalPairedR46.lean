import Feit.E7OrderFourOriginalCensusR46
import Feit.E7D4OriginalFamilyInputsR46

/-! The original order-four split diagonal pairs and the faithful twisted
series have their full-character-stabilizer matched realizations. The same
raw family supplies each actual restriction occurrence, census and matched
construction. Only the arbitrary-label order-four interface is reused;
A3²A1 component covariance and original partition/Jordan binding are
separate precise cited source clauses, not copied D4 interpretations. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderFourOriginalPairedR46
open E7OrderFourOriginalLabelsR46 E7OrderFourOriginalCensusR46
open E7D4OriginalFamilyInputsR46 E7A7OriginalFamilyR44

variable {N : Type} [Group N] [Fintype N]

/-- The10 diagonal parent labels give20 actual split-series constituents,
with their original full-actor matched constructions. -/
theorem original_split_paired20 (P : FamilySource N SplitLabel component) :
    Nat.card (originalSeries P.jdEmbedding (pairedSeries P.componentSource)) = 20 ∧
    ∀ chi ∈ originalSeries P.jdEmbedding (pairedSeries P.componentSource), P.Matched chi := by
  refine ⟨(original_split_partition_on_group P.componentSource P.jdEmbedding).2.2.1, ?_⟩
  rintro chi ⟨i,hi⟩
  exact P.fixed_matched chi (pairedLabel i) (paired_fixed i) hi

/-- The actual twisted series has10 partition labels,20 constituents, and
all20 original full-character-stabilizer matched constructions. -/
theorem original_twisted_paired20 (P : FamilySource N TwistedLabel id) :
    Nat.card (originalSeries P.jdEmbedding P.EN) = 20 ∧
    ∀ chi ∈ originalSeries P.jdEmbedding P.EN, P.Matched chi := by
  refine ⟨(Nat.card_congr (seriesEquiv P.jdEmbedding P.EN)).trans
    (original_twisted20 P.componentSource).1, ?_⟩
  intro chi hchi
  obtain ⟨label,hi⟩ := P.hFrom _ hchi
  exact P.fixed_matched chi label rfl hi

end Feit.E7OrderFourOriginalPairedR46
