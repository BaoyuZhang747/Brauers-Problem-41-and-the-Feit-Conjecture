import Feit.LangFixedTransporterR3
import Feit.ConjugationStandardFactorR6

/-! Exact detector for the distinction between a preserved corrected action
and its preferred factor. No normalizer membership is assumed or inferred
from corrected preservation alone. -/
namespace Feit.InnerCorrectedActionDetectorR7
variable {G : Type*} [Group G]

theorem preferred_preserves_iff_normalizer (U : Subgroup G) (t : G) (a : MulAut G)
    (hcorrected : ∀x,(MulAut.conj t*a) x∈U ↔x∈U) :
    (∀x,a x∈U ↔x∈U) ↔t∈Subgroup.normalizer (U:Set G) := by
  constructor
  · intro ha
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    obtain ⟨y,rfl⟩ := a.surjective x
    exact (ha y).trans (hcorrected y).symm
  · intro ht x
    exact (Subgroup.mem_normalizer_iff.mp ht (a x)).trans (hcorrected x)

end Feit.InnerCorrectedActionDetectorR7
