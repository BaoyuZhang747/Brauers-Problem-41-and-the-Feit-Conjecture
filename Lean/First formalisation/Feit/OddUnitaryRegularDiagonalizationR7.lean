import Feit.FiniteFrobeniusRegularDiagonalizationR7
import Feit.OddUnitaryStandardEmbeddingR6

/-! Actual diagonalization of the original odd unitary trace-form factor.
The eigenbasis uses the SAME embedded quadratic field and the original
regular basis; the standard-unitary conjugator also retains the original
Grove isometry. At this stage the eigenvalues are in q-squared order.
The odd-cycle reindexing to inverse-Frobenius order is separate. -/

noncomputable section
open scoped Classical
namespace Feit.OddUnitaryRegularDiagonalizationR7
open Matrix FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open QuadraticFiniteFieldTraceOneR2 QuadraticScalarFrobeniusR6
open FiniteFieldFixedMatricesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (r : ℕ) (hr : 0 < r)

def regularConjugator : GeneralLinearGroup (Fin r) L := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := F) K
  letI : Finite K := finite_extension F K hquad
  exact FiniteFrobeniusRegularDiagonalizationR7.conjugator K L r hr

theorem regular_conjugation (x : fixedTorus (inverseFrobenius F L) r) :
    regularConjugator F K L hquad e r hr *
      unitEmbedding e.toRingHom (OddUnitaryTorusActionR6.regular F K L hquad e r hr x) *
        (regularConjugator F K L hquad e r hr)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
        (fun j => (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j.val] x.val) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := F) K
  letI : Finite K := finite_extension F K hquad
  let u := OddUnitaryTorusActionR6.torusUnit F K L hquad e r x
  let y := FiniteFrobeniusFixedFieldR6.unitsEquiv K L r u
  have hy : y.val = x.val := by
    apply Units.ext
    exact OddUnitaryTorusActionR6.torusUnit_val F K L hquad e r x
  have hh := FiniteFrobeniusRegularDiagonalizationR7.embedding_conjugation K L r hr y
  have he : FiniteFrobeniusRegularCarrierR6.embedding K L r hr y =
      OddUnitaryTorusActionR6.regular F K L hquad e r hr x := by
    change FiniteFieldMatrixCarrier.regular (FiniteFrobeniusFixedFieldR6.basis K L r hr)
      ((FiniteFrobeniusFixedFieldR6.unitsEquiv K L r).symm y) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [he] at hh
  change regularConjugator F K L hquad e r hr *
    unitEmbedding e.toRingHom (OddUnitaryTorusActionR6.regular F K L hquad e r hr x) *
      (regularConjugator F K L hquad e r hr)⁻¹ = _ at hh
  rw [hh]
  congr 1
  funext j
  exact congrArg (fun z => (FiniteMatrixPrimaryOrbitsR3.scalarFrobenius K L)^[j.val] z) hy

variable (ho : Odd r)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

def conjugator : GeneralLinearGroup (Fin r) L :=
  regularConjugator F K L hquad e r hr *
    unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.isometry F K L hquad e r hr ho hGrove)

theorem embedding_conjugation (x : fixedTorus (inverseFrobenius F L) r) :
    conjugator F K L hquad e r hr ho hGrove *
      unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.embedding F K L hquad e r hr ho hGrove x).val *
        (conjugator F K L hquad e r hr ho hGrove)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
        (fun j => (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j.val] x.val) := by
  rw [OddUnitaryStandardEmbeddingR6.embedding_val, map_mul, map_mul, map_inv]
  unfold conjugator
  calc
    _ = regularConjugator F K L hquad e r hr *
        unitEmbedding e.toRingHom (OddUnitaryTorusActionR6.regular F K L hquad e r hr x) *
          (regularConjugator F K L hquad e r hr)⁻¹ := by group
    _ = _ := regular_conjugation F K L hquad e r hr x

def primalConjugator : GeneralLinearGroup (Fin r) L :=
  (conjugator F K L hquad e r hr ho hGrove)⁻¹

theorem embedding_diagonal (x : fixedTorus (inverseFrobenius F L) r) :
    unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.embedding F K L hquad e r hr ho hGrove x).val =
      primalConjugator F K L hquad e r hr ho hGrove *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
          (fun j => (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j.val] x.val) *
        (primalConjugator F K L hquad e r hr ho hGrove)⁻¹ := by
  have hh := embedding_conjugation F K L hquad e r hr ho hGrove x
  unfold primalConjugator
  rw [inv_inv, ← hh]
  group

end Feit.OddUnitaryRegularDiagonalizationR7
