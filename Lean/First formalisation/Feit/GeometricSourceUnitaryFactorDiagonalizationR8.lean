import Feit.EvenUnitaryStandardDiagonalizationR8
import Feit.OddUnitaryFrobeniusCocycleR8
import Feit.GeometricSourceUnitaryTorusR6

/-! Every actual source unitary cycle factor has a constructed cyclic
diagonalizer and its precise Frobenius cocycle. The parity split uses
the original factor definition, including its actual dimension cast. -/

noncomputable section
open scoped Classical
namespace Feit.GeometricSourceUnitaryFactorDiagonalizationR8
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open FiniteFieldFixedMatricesR3 FiniteTorusCharacterFourierR3
open FiniteUnitaryEigenKernelProfilesR3 ProjectiveDiagonalCentralizerR6

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

theorem exists_conjugator (r : ℕ) (hr : 0 < r) :
    ∃ G : GeneralLinearGroup (Fin r) L,
      inverseTranspose (coefficients (qFrobeniusEquiv F L) G) =
        (permutationUnit L (finRotate r))⁻¹ * G ∧
      ∀ x : fixedTorus (inverseFrobenius F L) r,
        G * unitEmbedding e.toRingHom
          (GeometricSourceUnitaryTorusR6.factor F K L hquad e hGrove r hr x).val * G⁻¹ =
            diagonalUnit L (Fin r) (fun j => (inverseFrobenius F L)^[j.val] x.val) := by
  by_cases ho : Odd r
  · refine ⟨OddUnitaryInverseCycleDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove,
      OddUnitaryFrobeniusCocycleR8.conjugator_frobenius F K L hquad e r hr ho hGrove, ?_⟩
    intro x
    simpa only [GeometricSourceUnitaryTorusR6.factor, dif_pos ho] using
      OddUnitaryInverseCycleDiagonalizationR7.embedding_conjugation F K L hquad e r hr ho hGrove x
  · obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp ho
    have hrs : r=2*s := by omega
    clear hs
    subst r
    have hspos : 0<s := by omega
    have hf : GeometricSourceUnitaryTorusR6.factor F K L hquad e hGrove (2*s) hr =
        FiniteUnitaryEvenCycleR6.embedding F K L hquad e s hspos := by
      unfold GeometricSourceUnitaryTorusR6.factor
      rw [dif_neg ho]
      generalize_proofs hcast hpositive
      generalize ht : 2*s/2=t at hcast hpositive ⊢
      have hts : t=s := by omega
      clear ht
      subst t
      rfl
    refine ⟨EvenUnitaryStandardDiagonalizationR8.conjugator F K L hquad e s hspos,
      EvenUnitaryStandardDiagonalizationR8.conjugator_frobenius F K L hquad e s hspos, ?_⟩
    intro x
    rw [hf]
    exact EvenUnitaryStandardDiagonalizationR8.embedding_conjugation F K L hquad e s hspos x

def conjugator (r : ℕ) (hr : 0 < r) : GeneralLinearGroup (Fin r) L :=
  (exists_conjugator F K L hquad e hGrove r hr).choose

theorem conjugator_frobenius (r : ℕ) (hr : 0 < r) :
    inverseTranspose (coefficients (qFrobeniusEquiv F L) (conjugator F K L hquad e hGrove r hr)) =
      (permutationUnit L (finRotate r))⁻¹ * conjugator F K L hquad e hGrove r hr :=
  (exists_conjugator F K L hquad e hGrove r hr).choose_spec.1

theorem embedding_conjugation (r : ℕ) (hr : 0 < r)
    (x : fixedTorus (inverseFrobenius F L) r) :
    conjugator F K L hquad e hGrove r hr * unitEmbedding e.toRingHom
      (GeometricSourceUnitaryTorusR6.factor F K L hquad e hGrove r hr x).val *
        (conjugator F K L hquad e hGrove r hr)⁻¹ =
      diagonalUnit L (Fin r) (fun j => (inverseFrobenius F L)^[j.val] x.val) :=
  (exists_conjugator F K L hquad e hGrove r hr).choose_spec.2 x

end Feit.GeometricSourceUnitaryFactorDiagonalizationR8
