import Feit.ConstantFourthMatrixDescentR23
import Feit.FourthFixedFieldFrobeniusR23
import Feit.TypeA4PairPositiveFourthCertificateR22
import Feit.TypeA4PairMatrixFrobeniusR21
import Feit.TypeA4PairRootFieldEmbeddingR22

/-! An actual GL conjugator over the canonical fourth fixed field for the
SAME original positive word power. Its literal embedding gives the ambient
Frobenius conjugation square. No source-group normalization is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFourthMatrixConjugatorR23
open Matrix TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairPositiveFourthCertificateR22 TypeA4PairMatrixFrobeniusR21
open TypeA4PairRootFieldEmbeddingR22 FrobeniusFixedSubfieldR22
open FourthFixedFieldFrobeniusR23 MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

theorem embedded_coefficients (C : GeneralLinearGroup Index (fixedSubfield L p 4)) :
    coefficients (iterateFrobeniusEquiv L p 1)
        (unitEmbedding (fixedSubfield L p 4).subtype C) =
      unitEmbedding (fixedSubfield L p 4).subtype
        (coefficients (primeFrobenius L p) C) := by
  apply Units.ext
  ext i j
  change (C.val i j : L) ^ (p ^ 1) = (C.val i j : L) ^ p
  rw [pow_one]

theorem exists_original_conjugator (n : ℕ) :
    ∃ C : GeneralLinearGroup Index (fixedSubfield L p 4),
      coefficients (primeFrobenius L p) C =
        positiveLiftUnit (fixedSubfield L p 4) ^ n * C ∧
      coefficients (iterateFrobeniusEquiv L p 1)
          (unitEmbedding (fixedSubfield L p 4).subtype C) =
        positiveLiftUnit L ^ n * unitEmbedding (fixedSubfield L p 4).subtype C ∧
      ∀ g : GeneralLinearGroup Index L,
        coefficients (iterateFrobeniusEquiv L p 1)
            ((unitEmbedding (fixedSubfield L p 4).subtype C)⁻¹ * g *
              unitEmbedding (fixedSubfield L p 4).subtype C) =
          (unitEmbedding (fixedSubfield L p 4).subtype C)⁻¹ *
            ((positiveLiftUnit L ^ n)⁻¹ *
              coefficients (iterateFrobeniusEquiv L p 1) g * positiveLiftUnit L ^ n) *
            unitEmbedding (fixedSubfield L p 4).subtype C := by
  have ha : GeneralLinearGroup.map (primeFrobenius L p).toRingHom
      (positiveLiftUnit (fixedSubfield L p 4) ^ n) =
        positiveLiftUnit (fixedSubfield L p 4) ^ n := by
    change coefficients (primeFrobenius L p) (_ ^ n) = _
    rw [map_pow, coefficients_positiveLiftUnit]
  have hfour : (positiveLiftUnit (fixedSubfield L p 4) ^ n) ^ 4 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 4, pow_mul, positiveLiftUnit_pow_four, one_pow]
  obtain ⟨C, hC⟩ := ConstantFourthMatrixDescentR23.exists_conjugator
    (positiveLiftUnit (fixedSubfield L p 4) ^ n) (primeFrobenius L p)
    ha hfour (primeFrobenius_order L p)
  have he : coefficients (iterateFrobeniusEquiv L p 1)
      (unitEmbedding (fixedSubfield L p 4).subtype C) =
        positiveLiftUnit L ^ n * unitEmbedding (fixedSubfield L p 4).subtype C := by
    rw [embedded_coefficients]
    change unitEmbedding (fixedSubfield L p 4).subtype
        (GeneralLinearGroup.map (primeFrobenius L p).toRingHom C) = _
    rw [hC, map_mul, map_pow, unitEmbedding_positiveLiftUnit]
  refine ⟨C, hC, he, ?_⟩
  intro g
  exact ConstantFourthMatrixDescentR23.conjugation_square
    (positiveLiftUnit L ^ n) (unitEmbedding (fixedSubfield L p 4).subtype C)
    (iterateFrobeniusEquiv L p 1) he g

end Feit.TypeA4PairFourthMatrixConjugatorR23
