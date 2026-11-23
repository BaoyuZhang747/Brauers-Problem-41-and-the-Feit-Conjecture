import Feit.SeparableRegularDiagonalizationR7
import Feit.FiniteFrobeniusEmbeddingEnumerationR7
import Feit.FiniteFrobeniusRegularCarrierR6
import Feit.FiniteFieldFixedMatricesR3

/-! The original regular torus inside GL(Fin r,F) is simultaneously
conjugated to its literal q-Frobenius diagonal tuple over the SAME L.
Both the basis and the fixed-subfield units equivalence are the original
ones. The conjugator is constructed from all actual field embeddings. -/

noncomputable section
open scoped Classical
namespace Feit.FiniteFrobeniusRegularDiagonalizationR7
open Matrix FiniteFrobeniusFixedFieldR6 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteFrobeniusPowerTransformR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (r : ℕ) (hr : 0 < r)

def conjugator : GeneralLinearGroup (Fin r) L := by
  letI : Finite (field F L r) := finite F L r hr
  exact SeparableRegularDiagonalizationR7.conjugator F (field F L r) L (Fin r)
    (basis F L r hr) (FiniteFrobeniusEmbeddingEnumerationR7.embeddingsEquiv F L r hr)

theorem conjugator_entry (i j : Fin r) :
    (conjugator F L r hr).val i j = ((basis F L r hr j : field F L r) : L) ^
      (Nat.card F ^ i.val) :=
  FiniteFrobeniusEmbeddingEnumerationR7.embeddingsEquiv_apply F L r hr i (basis F L r hr j)

theorem embedding_conjugation (x : fixedTorus (scalarFrobenius F L) r) :
    conjugator F L r hr *
      FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
        (FiniteFrobeniusRegularCarrierR6.embedding F L r hr x) * (conjugator F L r hr)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
        (fun j => (scalarFrobenius F L)^[j.val] x.val) := by
  letI : Finite (field F L r) := finite F L r hr
  have hh := SeparableRegularDiagonalizationR7.regular_conjugation
    F (field F L r) L (Fin r) (basis F L r hr)
    (FiniteFrobeniusEmbeddingEnumerationR7.embeddingsEquiv F L r hr)
    ((unitsEquiv F L r).symm x)
  change conjugator F L r hr *
      FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
        (FiniteFrobeniusRegularCarrierR6.embedding F L r hr x) * (conjugator F L r hr)⁻¹ = _ at hh
  rw [hh]
  congr 1
  funext j
  apply Units.ext
  change FiniteFrobeniusEmbeddingEnumerationR7.embeddingsEquiv F L r hr j
    (((unitsEquiv F L r).symm x).val) = _
  rw [FiniteFrobeniusEmbeddingEnumerationR7.embeddingsEquiv_apply,
    unitsEquiv_symm_val, linear_iterate, Units.val_pow_eq_pow_val]

def primalConjugator : GeneralLinearGroup (Fin r) L := (conjugator F L r hr)⁻¹

theorem embedding_diagonal (x : fixedTorus (scalarFrobenius F L) r) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (FiniteFrobeniusRegularCarrierR6.embedding F L r hr x) =
      primalConjugator F L r hr *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
          (fun j => (scalarFrobenius F L)^[j.val] x.val) * (primalConjugator F L r hr)⁻¹ := by
  have hh := embedding_conjugation F L r hr x
  unfold primalConjugator
  rw [inv_inv, ← hh]
  group

end Feit.FiniteFrobeniusRegularDiagonalizationR7
