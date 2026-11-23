import Feit.LinearCharacters
import Mathlib.GroupTheory.Exponent

/-!
# The ordinary character conductor divides the group exponent

This proves the divisibility assertion in the manuscript introduction. The
exponent is mathlib's actual least positive common exponent of the group.
-/

noncomputable section

namespace Feit
namespace OrdinaryIrreducibleCharacter

variable {G : Type*} [Group G] [Finite G]

/-- Every eigenvalue of a representation matrix is an exponent-th root of unity. -/
theorem charpoly_root_pow_exponent (χ : OrdinaryIrreducibleCharacter G) (g : G)
    {z : ℂ} (hz : (χ.representation g).charpoly.IsRoot z) :
    z ^ Monoid.exponent G = 1 := by
  have heigen :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (χ.representation g) z).mpr hz
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heigen
  have hpower : (χ.representation g) ^ Monoid.exponent G = 1 := by
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have hvector := hv.pow_apply (Monoid.exponent G)
  rw [hpower, Module.End.one_apply] at hvector
  apply smul_left_injective ℂ hv.2
  simpa only [one_smul] using hvector.symm

/-- Ordinary character values lie in the cyclotomic field of the group exponent. -/
theorem field_le_cyclotomic_exponent (χ : OrdinaryIrreducibleCharacter G) :
    χ.field ≤ cyclotomicField (Monoid.exponent G) := by
  apply characterField_le_iff.mpr
  intro g
  change LinearMap.trace ℂ _ (χ.representation g) ∈ cyclotomicField (Monoid.exponent G)
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IntermediateField.multiset_sum_mem
  intro z hz
  apply mem_cyclotomicField_of_pow_eq_one
  exact χ.charpoly_root_pow_exponent g
    ((Polynomial.mem_roots (χ.representation g).charpoly_monic.ne_zero).mp hz)

/-- The introduction's conductor-divides-exponent assertion for an actual
ordinary irreducible character. -/
theorem conductor_dvd_exponent (χ : OrdinaryIrreducibleCharacter G) :
    characterConductor χ.character ∣ Monoid.exponent G := by
  exact conductor_dvd_cyclotomic_index
    (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
    χ.field_le_cyclotomic_exponent

end OrdinaryIrreducibleCharacter
end Feit
