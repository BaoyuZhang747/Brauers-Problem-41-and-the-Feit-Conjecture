import Feit.LocalGlobalCyclotomicAmbient
import Feit.CyclotomicRootExclusionFinite

/-! Source-facing common ambient choice for a number field inside the concrete
cyclotomic closure. The conductor is derived from a finite basis, rather than
supplied as a strengthened hypothesis. -/

noncomputable section
namespace Feit.LocalGlobalCyclotomicAmbient

variable (A : Type*) [Group A] [Finite A]
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (t : cyclotomicClosure) (m : ℕ)

/-- The finite ambient choice under the source's number-field hypothesis. -/
def chooseNumberFieldAmbient (hK : K ≤ cyclotomicClosure) (hm : 0 < m) :
    Ambient A K t m :=
  chooseAmbient A K t m (hasCyclotomicConductor_of_finiteDimensional K hK) hm

/-- All character values, t and the m-th roots share one finite cyclotomic
field, directly from the number-field and closure hypotheses. -/
theorem exists_common_cyclotomic_index_of_numberField
    (hK : K ≤ cyclotomicClosure) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ K ≤ cyclotomicField n ∧
      (t : ℂ) ∈ cyclotomicField n ∧ cyclotomicField m ≤ cyclotomicField n ∧
      (∀ X : Irr A, X.field ≤ cyclotomicField n) ∧
      0 < conductor (cyclotomicField n) :=
  exists_common_cyclotomic_index A K t m
    (hasCyclotomicConductor_of_finiteDimensional K hK) hm

end Feit.LocalGlobalCyclotomicAmbient
