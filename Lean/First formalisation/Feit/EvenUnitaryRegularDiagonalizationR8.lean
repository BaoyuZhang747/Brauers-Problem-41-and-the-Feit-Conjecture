import Feit.FiniteUnitaryEvenCycleR6
import Feit.OddUnitaryRegularDiagonalizationR7
import Feit.FiniteRegularFrobeniusCocycleR7

/-! The even unitary cycle retains its actual regular K-basis. Its
evaluation matrix diagonalizes the first block, and its inverse-conjugate
transpose diagonalizes the paired block. The q-squared cocycle is derived
over the SAME quadratic embedding. -/

noncomputable section
open scoped Classical
namespace Feit.EvenUnitaryRegularDiagonalizationR8
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open QuadraticFiniteFieldTraceOneR2 QuadraticScalarFrobeniusR6
open FiniteFieldFixedMatricesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (s : ℕ) (hs : 0 < s)

abbrev regularConjugator := OddUnitaryRegularDiagonalizationR7.regularConjugator F K L hquad e s hs

theorem regular_conjugation (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    regularConjugator F K L hquad e s hs *
      unitEmbedding e.toRingHom (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x) *
        (regularConjugator F K L hquad e s hs)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin s)
        (fun j => (frobenius F K L hquad e)^[j.val] x.val) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := F) K
  letI : Finite K := finite_extension F K hquad
  have hh := FiniteFrobeniusRegularDiagonalizationR7.embedding_conjugation K L s hs
    (FiniteUnitaryEvenCycleR6.quadraticTorusEquiv F K L hquad e s x)
  rw [FiniteUnitaryEvenCycleR6.quadraticTorusEquiv_val] at hh
  exact hh

theorem square_frobenius :
    coefficients (qFrobeniusEquiv F L)
      (coefficients (qFrobeniusEquiv F L) (regularConjugator F K L hquad e s hs)) =
    (permutationUnit L (finRotate s))⁻¹ * regularConjugator F K L hquad e s hs := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := F) K
  letI : Finite K := finite_extension F K hquad
  have he : (qFrobeniusEquiv F L).trans (qFrobeniusEquiv F L) = qFrobeniusEquiv K L := by
    ext x
    simp only [RingEquiv.trans_apply, qFrobeniusEquiv_apply,
      ← pow_mul, card_eq F K hquad, pow_two]
  have hm : coefficients (qFrobeniusEquiv F L)
      (coefficients (qFrobeniusEquiv F L) (regularConjugator F K L hquad e s hs)) =
      coefficients (qFrobeniusEquiv K L) (regularConjugator F K L hquad e s hs) := by
    apply Units.ext
    ext i j
    exact congrArg (fun τ : L ≃+* L => τ ((regularConjugator F K L hquad e s hs).val i j)) he
  rw [hm]
  exact FiniteRegularFrobeniusCocycleR7.conjugator_frobenius K L s hs

theorem embedded_pairedAuto (A : GeneralLinearGroup (Fin s) K) :
    unitEmbedding e.toRingHom (MarkedUnitaryLeviFactorsR6.pairedAuto F K hquad (Fin s) A) =
      inverseTranspose (coefficients (qFrobeniusEquiv F L) (unitEmbedding e.toRingHom A)) := by
  apply Units.ext
  ext i j
  exact embedded_sigma F K L hquad e (A.inv j i)

theorem paired_conjugation (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (regularConjugator F K L hquad e s hs)) *
      unitEmbedding e.toRingHom (MarkedUnitaryLeviFactorsR6.pairedAuto F K hquad (Fin s)
        (FiniteUnitaryEvenCycleR6.regular F K L hquad e s hs x)) *
      (inverseTranspose (coefficients (qFrobeniusEquiv F L)
        (regularConjugator F K L hquad e s hs)))⁻¹ =
    inverseTranspose (coefficients (qFrobeniusEquiv F L)
      (ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin s)
        (fun j => (frobenius F K L hquad e)^[j.val] x.val))) := by
  rw [embedded_pairedAuto]
  have hh := congrArg (fun A => inverseTranspose (coefficients (qFrobeniusEquiv F L) A))
    (regular_conjugation F K L hquad e s hs x)
  simpa only [map_mul, map_inv] using hh

end Feit.EvenUnitaryRegularDiagonalizationR8
