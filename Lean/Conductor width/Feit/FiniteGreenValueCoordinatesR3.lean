import Feit.MultialphabetHallLittlewoodBasisR3
import Feit.CharacteristicBasisNormalizationR3
import Feit.FinitePrimaryBasisIndicesR3
import Feit.FiniteGreenNumeratorVectorsR3

/-! Actual coefficient extraction for the finite Green/Thiem--Vinroot
expression. The basis is constructed from the original integral
Hall--Littlewood inputs by proved specialization and product coordinates,
then rescaled by its literal characteristic-map normalization. It is not
supplied as data. Concrete matrix values are assembled in a companion. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteGreenValueCoordinatesR3
open PartitionJordanStringsR3 FinitePrimaryBasisIndicesR3
open FiniteGreenNumeratorVectorsR3 CharacteristicBasisNormalizationR3
open MultialphabetSymmetricCoordinatesR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (d : O → ℕ) (n : ℕ) (hd : ∀ o, 0 < d o) (Q : ℚ) (hQ : Q ≠ 0)

def characteristicBasis : Module.Basis (Index d n) ℚ (space ℚ d n n) :=
  normalizedBasis d Q hQ (labels d n)
    (MultialphabetHallLittlewoodBasisR3.orbitBasis h hb d n n hd Q)

theorem characteristicBasis_val (i : Index d n) :
    (characteristicBasis h hb d n hd Q hQ i).val =
      normalizingScalar d Q (labels d n i) •
        ∏ o, MvPolynomial.rename (fun j => (o,j))
          (MvPolynomial.map (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ d o)⁻¹)
            (HallLittlewoodIntegralBasisInputR3.polynomial h (i.2 o))) := by
  rw [characteristicBasis, normalizedBasis_apply]
  exact congrArg (fun p => normalizingScalar d Q (labels d n i) • p)
    (MultialphabetHallLittlewoodBasisR3.orbitBasis_val h hb d n n hd Q i)

def linearCoordinate (lam : PartitionOf n) (i : Index d n) : ℚ :=
  (characteristicBasis h hb d n hd Q hQ).repr (linearVector d n lam) i

def unitaryCoordinate (lam : PartitionOf n) (i : Index d n) : ℚ :=
  (characteristicBasis h hb d n hd Q hQ).repr (unitaryVector d n lam) i

theorem linearCoordinate_eq (lam : PartitionOf n) (i : Index d n) :
    linearCoordinate h hb d n hd Q hQ lam i =
      Q ^ weightedStatistic d (labels d n i) *
        (MultialphabetHallLittlewoodBasisR3.orbitBasis h hb d n n hd Q).repr
          (linearVector d n lam) i :=
  normalizedBasis_repr d Q hQ (labels d n) _ _ i

theorem unitaryCoordinate_eq (lam : PartitionOf n) (i : Index d n) :
    unitaryCoordinate h hb d n hd Q hQ lam i =
      Q ^ weightedStatistic d (labels d n i) *
        (MultialphabetHallLittlewoodBasisR3.orbitBasis h hb d n n hd Q).repr
          (unitaryVector d n lam) i :=
  normalizedBasis_repr d Q hQ (labels d n) _ _ i

theorem unitaryCoordinate_eq_signed (lam : PartitionOf n) (i : Index d n) :
    unitaryCoordinate h hb d n hd Q hQ lam i =
      (-1 : ℚ) ^ (n / 2 + FiniteGreenAlphabetR3.partitionStatistic lam.val.transpose) *
        linearCoordinate h hb d n hd Q hQ lam i := by
  unfold unitaryCoordinate linearCoordinate
  rw [unitaryVector_eq_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem linear_expansion (lam : PartitionOf n) :
    ∑ i : Index d n, linearCoordinate h hb d n hd Q hQ lam i •
      characteristicBasis h hb d n hd Q hQ i = linearVector d n lam :=
  (characteristicBasis h hb d n hd Q hQ).sum_repr _

theorem unitary_expansion (lam : PartitionOf n) :
    ∑ i : Index d n, unitaryCoordinate h hb d n hd Q hQ lam i •
      characteristicBasis h hb d n hd Q hQ i = unitaryVector d n lam :=
  (characteristicBasis h hb d n hd Q hQ).sum_repr _

end Feit.FiniteGreenValueCoordinatesR3
