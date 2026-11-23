import Feit.ClassicalAmbientRawActionR8
import Feit.SourceLinearConcretePrimalR7
import Feit.SourceLinearCorrectedWordR7
import Feit.StandardLinearOuterFactorsR7
import Feit.SourceOptionalWordMatrixR8

/-! Literal original optional graph/field recognition with identity index correction.
No scalar-label multiplicity invariance or lower-subgroup preservation is required.
The rational correction uses the SAME original Lang solution and quadratic embedding. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearAmbientRawRecognitionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceLinearConcretePrimalR7 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 SourceOptionalWordMatrixR8
open ClassicalBlockRationalDLInterfaceR7 MatrixPermutationConjugationR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (b : Bool) (k : ℕ) (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang

def inner : GeneralLinearGroup (Fin n) F :=
  SourceLinearCorrectedWordR7.finiteConjugator F L d n lam hn hLang 1
    (fun _ => rfl) b (iterateFrobeniusEquiv L p k)

theorem inner_embedding :
    unitEmbedding (algebraMap F L) (inner F L p d n lam hn b k hLang)=H*(matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ := by
  have hp := SourceLinearCorrectedWordR7.finiteConjugator_embedding F L d n lam hn hLang
    1 (fun _ => rfl) b (iterateFrobeniusEquiv L p k)
  simpa only [inner,SourceLinearCorrectedWordR7.correctionMatrix,permutationUnit,map_one,mul_one,MatrixGraphFieldWordR7.word,matrixAction] using hp

variable (tau : F≃+*F)
  (hs : ∀x,iterateFrobeniusEquiv L p k (algebraMap F L x)=
    algebraMap F L (tau x))

include hs in
theorem inner_action_matrix (x : GeneralLinearGroup (Fin n) L) (y : SpecialLinearGroup (Fin n) F)
    (hy : unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL y)=H*x*H⁻¹) :
    unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL
      ((LinearMatrixConjugationR3.specialLinear (inner F L p d n lam hn b k hLang)*SourceOptionalWordActionR8.linear F n b tau) y))=
      H*matrixAction L (iterateFrobeniusEquiv L p k) b x*H⁻¹ := by
  change unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL
    (LinearMatrixConjugationR3.specialLinear (inner F L p d n lam hn b k hLang)
      (SourceOptionalWordActionR8.linear F n b tau y)))=_
  rw [LinearMatrixConjugationR3.toGL_specialLinear,map_mul,map_mul,map_inv,
    ←SourceOptionalWordActionR8.linear_toGL]
  have he := MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) b tau
    (iterateFrobeniusEquiv L p k) hs (SpecialLinearGroup.toGL y)
  change unitEmbedding (algebraMap F L) (matrixAction F tau b (SpecialLinearGroup.toGL y))=
    matrixAction L (iterateFrobeniusEquiv L p k) b (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL y)) at he
  rw [he,inner_embedding,hy]
  simpa only [mul_one,one_mul,inv_one] using
    conjugator_action H 1 (matrixAction L (iterateFrobeniusEquiv L p k) b) x

variable (w : Index L (scalarFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn w hw
local notation "eG" => standardEquiv F L d n lam hn w hw hLang
local notation "A" => ClassicalAmbientRawActionR8.primalAction F L p D b
  (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k)

def standardAction : MulAut (SpecialLinearGroup (Fin n) F) := MulAut.congr eG A

theorem standard_action (x : rationalGroup F L D false) :
    eG (A x)=standardAction F L p d n lam hn b k hLang w hw (eG x) := by
  simp only [standardAction,MulAut.congr_apply,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem standard_matrix (x : rationalGroup F L D false) :
    unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (standardAction F L p d n lam hn b k hLang w hw (eG x)))=
      H*matrixAction L (iterateFrobeniusEquiv L p k) b (show GeneralLinearGroup (Fin n) L from x.val)*H⁻¹ := by
  rw [←standard_action,standard_embedding,ClassicalAmbientRawActionR8.primal_square,ambient_eq]
  simp only [permutationUnit,map_one,one_mul,mul_one,inv_one]
  rfl

include hs in
theorem recognition :
    standardAction F L p d n lam hn b k hLang w hw=LinearMatrixConjugationR3.specialLinear (inner F L p d n lam hn b k hLang)*SourceOptionalWordActionR8.linear F n b tau := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (eG).surjective y
  apply SpecialLinearGroup.toGL_injective
  apply unitEmbedding_injective (algebraMap F L)
  exact (standard_matrix F L p d n lam hn b k hLang w hw x).trans
    (inner_action_matrix F L p d n lam hn b k hLang tau hs x.val _
      (standard_embedding F L d n lam hn w hw hLang x)).symm

include hs in
theorem compensated (g : GeneralLinearGroup (Fin n) F) :
    LinearMatrixConjugationR3.specialLinear (g*(inner F L p d n lam hn b k hLang)⁻¹)*standardAction F L p d n lam hn b k hLang w hw=
      LinearMatrixConjugationR3.specialLinear g*SourceOptionalWordActionR8.linear F n b tau := by
  rw [recognition F L p d n lam hn b k hLang tau hs w hw]
  exact compensate (StandardLinearOuterFactorsR7.conjugationHom F (Fin n))
    g (inner F L p d n lam hn b k hLang) (SourceOptionalWordActionR8.linear F n b tau)

end Feit.SourceLinearAmbientRawRecognitionR8
