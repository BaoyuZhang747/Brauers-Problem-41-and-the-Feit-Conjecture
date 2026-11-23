import Feit.ResidueRootLiftExistence
import Feit.NumberFieldPrimitiveRootUnit
import Feit.PrimeRegularEigenvalues
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The actual prime-local number-field system supplies the Brauer root
inverse after residue scalar extension to its algebraic closure. The root
order is a divisor of the actual cyclotomic index and is prime to the actual
residue characteristic. No surjectivity onto the algebraic closure is used. -/

noncomputable section
namespace Feit.NumberFieldModularSystem

open NumberField

variable {F : Type*} [Field F] [NumberField F]
  (P : Ideal (𝓞 F)) [P.IsPrime]
  {ℓ n m : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]

/-- The coefficient field for absolute modular characters is the actual
algebraic closure of the actual prime-local residue field. -/
abbrev splittingResidueField := AlgebraicClosure (residueField F P)

omit [NumberField F] in
theorem splittingResidue_characteristic (hℓ : ℓ.Prime) :
    CharP (splittingResidueField P) ℓ := by
  let := characteristic_of_liesOver F P hℓ
  infer_instance

/-- An actual integral primitive root produces the inverse of the same
prime-local residue map on all roots of its order. -/
theorem compatibleRootLift_of_primitiveRoot
    (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n) {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    CompatibleResidueRootLift (localRing F P) (splittingResidueField P) n := by
  let : NeZero n := ⟨by intro hz; apply hn; simp [hz]⟩
  let := splittingResidue_characteristic P hℓ
  have hn' : (n : splittingResidueField P) ≠ 0 :=
    fun hz => hn ((CharP.cast_eq_zero_iff (splittingResidueField P) ℓ n).mp hz)
  exact CompatibleResidueRootLift.of_primitiveRoot hn'
    (NumberFieldPrimitiveRootUnit.localUnit hζ P)
    (NumberFieldPrimitiveRootUnit.localUnit_primitive hζ P)

/-- A finite cyclotomic field containing the required order supplies the
root datum; the choice is subsequently forced by actual residue reduction. -/
theorem compatibleRootLift_of_cyclotomic [NeZero m]
    [IsCyclotomicExtension {m} ℚ F]
    (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n) (hnm : n ∣ m) :
    CompatibleResidueRootLift (localRing F P) (splittingResidueField P) n := by
  let : NeZero n := ⟨by intro hz; apply hn; simp [hz]⟩
  let := splittingResidue_characteristic P hℓ
  obtain ⟨ζ, hζ⟩ := NumberFieldPrimitiveRootUnit.exists_localUnit_of_cyclotomic P hnm
  have hn' : (n : splittingResidueField P) ≠ 0 :=
    fun hz => hn ((CharP.cast_eq_zero_iff (splittingResidueField P) ℓ n).mp hz)
  exact CompatibleResidueRootLift.of_primitiveRoot hn' ζ hζ

/-- This is the exact exponent used by the genuine Brauer root-sum code.
Containing the group cardinality is a sufficient explicit index condition. -/
theorem compatiblePrimeRegularRootLift
    (G : Type*) [Group G] [Finite G] [NeZero m]
    [IsCyclotomicExtension {m} ℚ F]
    (hℓ : ℓ.Prime) (hcard : Nat.card G ∣ m) :
    CompatibleResidueRootLift (localRing F P) (splittingResidueField P)
      (primeRegularExponent ℓ G) := by
  apply compatibleRootLift_of_cyclotomic (m := m) P hℓ
  · exact Nat.not_dvd_ordCompl hℓ Nat.card_pos.ne'
  · exact (Nat.ordCompl_dvd (Nat.card G) ℓ).trans hcard

end Feit.NumberFieldModularSystem
