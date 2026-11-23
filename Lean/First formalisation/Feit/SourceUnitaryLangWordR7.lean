import Feit.StandardUnitaryLangRecognitionR7
import Feit.SourceUnitaryLangDescentR6

/-! Exact SAME-h recognition for a literal permutation-coefficient word
on the original fixed matrix group. The coordinate-square hypothesis here
is a reusable algebra interface; the concrete source actions discharge it
by their definitions in the following consumer. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLangWordR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceUnitaryFixedReindexR6 StandardUnitaryMatrixActionsR7
open StandardUnitaryLangRecognitionR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (q : Equiv.Perm (Index L (inverseFrobenius F L) d n lam))
  (hpq : Commute (frobeniusIndex F L d n lam) q) (sigma : L≃+*L) (b : Bool)

def innerElement : standardGU F K hquad n :=
  StandardUnitaryLangRecognitionR7.innerElement F L n (indexEquiv F L d n lam)
    (frobeniusIndex F L d n lam) q hpq
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)
    (SourceUnitaryLangDescentR6.solution_equation F L d n lam hn hLang)
    sigma b K hquad e

theorem innerElement_embedding :
    unitEmbedding e.toRingHom (innerElement F L d n lam hn hLang K hquad e q hpq sigma b).val=
      SourceUnitaryLangDescentR6.solution F L d n lam hn hLang *
        reindexGL F L d n lam (permutationUnit L q) *
        (matrixAction L sigma b (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang))⁻¹ :=
  StandardUnitaryLangRecognitionR7.innerElement_embedding F L n (indexEquiv F L d n lam)
    (frobeniusIndex F L d n lam) q hpq _ _ sigma b K hquad e

omit [IsAlgClosed L] in
theorem reindex_word (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    reindexGL F L d n lam
      (Units.mapEquiv (Matrix.reindexRingEquiv L q).toMulEquiv (matrixAction L sigma b g))=
      reindexGL F L d n lam (permutationUnit L q)*
        matrixAction L sigma b (reindexGL F L d n lam g)*
        (reindexGL F L d n lam (permutationUnit L q))⁻¹ := by
  rw [reindex_units_eq_conjugation,map_mul,map_mul,map_inv]
  exact congrArg (fun a => reindexGL F L d n lam (permutationUnit L q)*a*
    (reindexGL F L d n lam (permutationUnit L q))⁻¹)
      (matrixAction_reindex L (indexEquiv F L d n lam) sigma b g).symm

theorem recognition (tau : K≃+*K) (hs : ∀x,sigma (e x)=e (tau x))
    (A : MulAut (fixedSubgroup (corrected F L d n lam)))
    (hA : ∀x,(A x).val=Units.mapEquiv (Matrix.reindexRingEquiv L q).toMulEquiv
      (matrixAction L sigma b x.val)) :
    MulAut.congr (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e) A=
      MulAut.conj (innerElement F L d n lam hn hLang K hquad e q hpq sigma b)*
        groupAction F n K hquad tau b := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).surjective y
  apply Subtype.ext
  apply unitEmbedding_injective e.toRingHom
  change unitEmbedding e.toRingHom
    (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
      (A ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
        (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e x)))).val=_
  rw [MulEquiv.symm_apply_apply,SourceUnitaryLangDescentR6.equiv_embedding]
  change _=unitEmbedding e.toRingHom
    (recognizedAction F L n (indexEquiv F L d n lam) (frobeniusIndex F L d n lam) q hpq
      (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)
      (SourceUnitaryLangDescentR6.solution_equation F L d n lam hn hLang)
      sigma b K hquad e tau
      (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e x)).val
  rw [recognizedAction_embedding,SourceUnitaryLangDescentR6.equiv_embedding,hA,
    reindex_word F L d n lam q sigma b]
  · simp only [reindexedPermutation,reindexGL,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
  · exact hs

end Feit.SourceUnitaryLangWordR7
