import Feit.LatticeReductionIndependence
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
An actual modular system obtained by localizing the ring of integers of a
number field at a nonzero prime. The residue characteristic is derived from
membership of the rational prime in that ideal. No lattice-independence or
character-theoretic conclusion is an input to this construction.
-/

noncomputable section
namespace Feit.NumberFieldModularSystem

open NumberField
open scoped nonZeroDivisors

variable (F : Type*) [Field F] [NumberField F]
  (P : Ideal (𝓞 F)) [P.IsPrime]

abbrev localRing := Localization.AtPrime P
abbrev residueField := IsLocalRing.ResidueField (localRing F P)

instance localAlgebra : Algebra (localRing F P) F :=
  IsLocalization.localizationAlgebraOfSubmonoidLe (localRing F P) F
    P.primeCompl (nonZeroDivisors (𝓞 F)) P.primeCompl_le_nonZeroDivisors

instance integralLocalTower : IsScalarTower (𝓞 F) (localRing F P) F :=
  IsLocalization.localization_isScalarTower_of_submonoid_le (localRing F P) F
    P.primeCompl (nonZeroDivisors (𝓞 F)) P.primeCompl_le_nonZeroDivisors

instance fractionField : IsFractionRing (localRing F P) F :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl
    (localRing F P) F

theorem discreteValuationRing (hP : P ≠ ⊥) : IsDiscreteValuationRing (localRing F P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) hP _

omit [NumberField F] in
theorem residue_characteristic {ℓ : ℕ} (hℓ : ℓ.Prime) (hPℓ : (ℓ : 𝓞 F) ∈ P) :
    CharP (residueField F P) ℓ := by
  apply (CharP.charP_iff_prime_eq_zero hℓ).2
  have h := (IsLocalization.AtPrime.to_map_mem_maximal_iff (localRing F P) P
    (ℓ : 𝓞 F)).2 hPℓ
  have hz := (IsLocalRing.residue_eq_zero_iff (R := localRing F P)
    (algebraMap (𝓞 F) (localRing F P) (ℓ : 𝓞 F))).2 h
  simpa only [map_natCast] using hz

/-- The actual localization, original fraction field and actual residue field
meet the coefficient hypotheses of Serre's lattice-independence theorem. -/
theorem system (hP : P ≠ ⊥) {ℓ : ℕ} (hℓ : ℓ.Prime) (hPℓ : (ℓ : 𝓞 F) ∈ P) :
    DVRModularSystem (localRing F P) F (residueField F P) where
  dvr := discreteValuationRing F P hP
  fractionField := inferInstance
  characteristicZero := inferInstance
  residue_surjective := IsLocalRing.residue_surjective
  residue_kernel := IsLocalRing.ker_residue
  residue_prime_characteristic := ⟨ℓ, hℓ, ⟨residue_characteristic F P hℓ hPℓ⟩⟩

end Feit.NumberFieldModularSystem
