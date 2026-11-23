import Feit.EvenUnitaryRegularDiagonalizationR8
import Feit.EvenUnitaryBlockCoordinatesR8

/-! The actual even-cycle paired embedding and its original hyperbolic
isometry share a constructed diagonalizer with the required unitary
Frobenius cocycle. All matrices retain the SAME quadratic embedding. -/

noncomputable section
open scoped Classical
namespace Feit.EvenUnitaryHyperbolicDiagonalizationR8
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open MarkedLinearParabolicGeometryR6 MarkedLinearLeviFactorsR6
open MarkedUnitaryHyperbolicFormR6 FiniteFieldFixedMatricesR3
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3

theorem assembleUnit_mul (L : Type*) [Field L] (s : ℕ) (g h : Factors L s 0) :
    assembleUnit L s 0 g * assembleUnit L s 0 h = assembleUnit L s 0 (g*h) := by
  apply Units.ext
  exact assemble_mul L s 0 _ _ _ _ _ _

theorem assembleUnit_inv (L : Type*) [Field L] (s : ℕ) (g : Factors L s 0) :
    (assembleUnit L s 0 g)⁻¹ = assembleUnit L s 0 g⁻¹ := by
  apply Units.ext
  rfl

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (s : ℕ) (hs : 0 < s)

def embeddedIsometry : GeneralLinearGroup (Index s 0) L :=
  unitEmbedding e.toRingHom (isometry F K hquad s 0)

theorem isometry_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (embeddedIsometry F K L hquad e s)) =
      formUnit L s 0 * embeddedIsometry F K L hquad e s := by
  have hh := congrArg (fun A : Matrix (Index s 0) (Index s 0) K => A.map e)
    (isometry_gram F K hquad s 0)
  have hm : ((isometry F K hquad s 0).val.map (QuadraticFiniteFieldTraceOneR2.sigma F K hquad)).map e =
      ((isometry F K hquad s 0).val.map e).map (qFrobeniusEquiv F L) := by
    ext i j
    exact QuadraticScalarFrobeniusR6.embedded_sigma F K L hquad e _
  have hH : (formUnit K s 0).val.map e = (formUnit L s 0).val := by
    ext i j
    simp only [Matrix.map_apply, formUnit, permutationUnit_apply]
    split <;> simp
  apply eq_of_inv_mul_eq_one
  apply Units.ext
  change (((isometry F K hquad s 0).val.map e).map (qFrobeniusEquiv F L)).transpose *
    ((formUnit L s 0).val * (isometry F K hquad s 0).val.map e) = 1
  simpa only [Matrix.map_mul, Matrix.transpose_map, hm, hH,
    Matrix.map_one e e.map_zero e.map_one, mul_assoc] using hh

def eigenbasis : GeneralLinearGroup (Index s 0) L :=
  EvenUnitaryBlockCoordinatesR8.eigenbasis L (qFrobeniusEquiv F L) s
    (EvenUnitaryRegularDiagonalizationR8.regularConjugator F K L hquad e s hs)

def conjugator : GeneralLinearGroup (Index s 0) L :=
  eigenbasis F K L hquad e s hs * embeddedIsometry F K L hquad e s

theorem conjugator_frobenius :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (conjugator F K L hquad e s hs)) =
      (permutationUnit L (EvenUnitaryBlockCoordinatesR8.rotation s))⁻¹ * conjugator F K L hquad e s hs := by
  unfold conjugator
  rw [map_mul, map_mul, isometry_frobenius, ← mul_assoc]
  rw [show inverseTranspose (coefficients (qFrobeniusEquiv F L) (eigenbasis F K L hquad e s hs)) *
      formUnit L s 0 = (permutationUnit L (EvenUnitaryBlockCoordinatesR8.rotation s))⁻¹ *
        eigenbasis F K L hquad e s hs from
    EvenUnitaryBlockCoordinatesR8.eigenbasis_cocycle L (qFrobeniusEquiv F L) s _
      (EvenUnitaryRegularDiagonalizationR8.square_frobenius F K L hquad e s hs)]
  exact mul_assoc _ _ _

theorem embedded_assemble (g : Factors K s 0) :
    unitEmbedding e.toRingHom (assembleUnit K s 0 g) =
      assembleUnit L s 0 (unitEmbedding e.toRingHom g.1, 1, unitEmbedding e.toRingHom g.2.2) := by
  apply Units.ext
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | rfl | exact e.map_zero

def eigenvalues (x : fixedTorus (inverseFrobenius F L) (2*s)) : Factors L s 0 :=
  let D := ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin s)
    (fun j => (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j.val] x.val)
  (D, 1, inverseTranspose (coefficients (qFrobeniusEquiv F L) D))

theorem eigenbasis_conjugation (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    eigenbasis F K L hquad e s hs * unitEmbedding e.toRingHom
      (MarkedUnitaryLeviFactorsR6.inverseHom F K hquad s 0
        (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x, 1)).val *
      (eigenbasis F K L hquad e s hs)⁻¹ = assembleUnit L s 0 (eigenvalues F K L hquad e s x) := by
  change eigenbasis F K L hquad e s hs * unitEmbedding e.toRingHom
    (assembleUnit K s 0 (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x, 1,
      MarkedUnitaryLeviFactorsR6.pairedAuto F K hquad (Fin s)
        (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x))) *
    (eigenbasis F K L hquad e s hs)⁻¹ = _
  rw [embedded_assemble]
  unfold eigenbasis EvenUnitaryBlockCoordinatesR8.eigenbasis
  rw [assembleUnit_inv, assembleUnit_mul, assembleUnit_mul]
  apply congrArg (assembleUnit L s 0)
  apply Prod.ext
  · exact EvenUnitaryRegularDiagonalizationR8.regular_conjugation F K L hquad e s hs x
  · apply Prod.ext
    · simp [eigenvalues]
    · exact EvenUnitaryRegularDiagonalizationR8.paired_conjugation F K L hquad e s hs x

theorem conjugator_diagonal (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    conjugator F K L hquad e s hs * unitEmbedding e.toRingHom
      ((isometry F K hquad s 0)⁻¹ *
        (MarkedUnitaryLeviFactorsR6.inverseHom F K hquad s 0
          (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x, 1)).val * isometry F K hquad s 0) *
      (conjugator F K L hquad e s hs)⁻¹ = assembleUnit L s 0 (eigenvalues F K L hquad e s x) := by
  rw [map_mul, map_mul, map_inv]
  unfold conjugator embeddedIsometry
  calc
    _ = eigenbasis F K L hquad e s hs * unitEmbedding e.toRingHom
        (MarkedUnitaryLeviFactorsR6.inverseHom F K hquad s 0
          (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x, 1)).val *
        (eigenbasis F K L hquad e s hs)⁻¹ := by group
    _ = _ := eigenbasis_conjugation F K L hquad e s hs x

end Feit.EvenUnitaryHyperbolicDiagonalizationR8
