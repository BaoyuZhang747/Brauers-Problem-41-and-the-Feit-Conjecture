import Feit.FiniteCyclotomicRealisation
import Feit.CharacterExponent

/-! Actual integral ordinary-character values. Finite-order operators have
root-of-unity eigenvalues, so their trace is integral over the integers.
For the constructed finite realization this gives literal values in its
ring of integers, with the original complex character recovered by inclusion. -/

noncomputable section
namespace Feit

variable {G : Type*} [Group G] [Finite G]

theorem OrdinaryIrreducibleCharacter.character_isIntegral
    (χ : OrdinaryIrreducibleCharacter G) (g : G) : IsIntegral ℤ (χ.character g) := by
  change IsIntegral ℤ (LinearMap.trace ℂ _ (χ.representation g))
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IsIntegral.multiset_sum
  intro z hz
  apply IsIntegral.of_pow (n := Monoid.exponent G)
    (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
  rw [χ.charpoly_root_pow_exponent g
    ((Polynomial.mem_roots (χ.representation g).charpoly_monic.ne_zero).mp hz)]
  exact isIntegral_one

theorem Irr.value_isIntegral (χ : Irr G) (g : G) : IsIntegral ℤ (χ g) := by
  rw [← χ.realization_character]
  exact χ.realization.character_isIntegral g

namespace FiniteCyclotomicRealisation

variable {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)

theorem trace_isIntegral (g : G) : IsIntegral ℤ (R.representation.character g) := by
  apply (isIntegral_algebraMap_iff (algebraMap R.field ℂ).injective).mp
  change IsIntegral ℤ (R.representation.character g : ℂ)
  rw [R.affords]
  exact χ.character_isIntegral g

def integralValue (g : G) : NumberField.RingOfIntegers R.field :=
  ⟨R.representation.character g, R.trace_isIntegral g⟩

@[simp] theorem integralValue_coe (g : G) :
    (R.integralValue g : R.field) = R.representation.character g := rfl

theorem integralValue_complex (g : G) :
    ((R.integralValue g : R.field) : ℂ) = χ.character g := R.affords g

end FiniteCyclotomicRealisation
end Feit
