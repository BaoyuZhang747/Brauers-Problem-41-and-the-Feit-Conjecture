import Feit.SpectralCentralizerFrobeniusLangR8
import Feit.SourceStandardFrobeniusIndexR7
import Feit.SourceParameterReindexR7

/-! The actual original scalar-label Frobenius permutation supplies the
source side of rational transporter correction. Its linear and unitary
specializations are literally the existing original index permutations.
All eigenvalues, multiplicity indices and the target Frobenius are retained. -/
noncomputable section
open scoped Classical
namespace Feit.ScalarLabelSpectralTransportR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open WeightCentralizerFixedDeterminantR7 FiniteFieldFixedMatricesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open WeightCentralizerFrobeniusPowerR6 StandardUnitaryMatrixActionsR7
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (b : Bool) (d n : ℕ) [Finite (fixedTorus (scalarAction L b (qFrobeniusEquiv F L)) d)]
local instance torusFintype : Fintype (fixedTorus (scalarAction L b (qFrobeniusEquiv F L)) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarAction L b (qFrobeniusEquiv F L)) d n)

 def sourcePermutation : Equiv.Perm (Index L (scalarAction L b (qFrobeniusEquiv F L)) d n lam) :=
  ScalarLabelAffineOrbitActionR6.indexAction L (scalarAction L b (qFrobeniusEquiv F L)) d n lam
    (scalarAction L b (qFrobeniusEquiv F L)) 1 (fun x => by
      simpa only [one_mul] using weight_frobenius L (scalarAction L b (qFrobeniusEquiv F L)) d n lam x)

theorem sourcePermutation_eigenvalue (i : Index L (scalarAction L b (qFrobeniusEquiv F L)) d n lam) :
    eigenvalue L (scalarAction L b (qFrobeniusEquiv F L)) d n lam
      (sourcePermutation F L b d n lam i)=
    scalarAction L b (qFrobeniusEquiv F L)
      (eigenvalue L (scalarAction L b (qFrobeniusEquiv F L)) d n lam i) := by
  exact one_mul _

variable [IsAlgClosed L] (I : Type*) [Fintype I] [DecidableEq I]
  (a : Index L (scalarAction L b (qFrobeniusEquiv F L)) d n lam ≃ I)

theorem transferred_matching (i:I) :
    (eigenvalue L (scalarAction L b (qFrobeniusEquiv F L)) d n lam ∘ a.symm)
      (SourceStandardFrobeniusIndexR7.transfer a (sourcePermutation F L b d n lam) i)=
    scalarAction L b (qFrobeniusEquiv F L)
      ((eigenvalue L (scalarAction L b (qFrobeniusEquiv F L)) d n lam ∘ a.symm) i) := by
  simp only [Function.comp_apply,SourceStandardFrobeniusIndexR7.transfer_apply,Equiv.symm_apply_apply]
  exact sourcePermutation_eigenvalue F L b d n lam (a.symm i)

theorem exists_transporter
    (hLinear : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hUnitary : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (e : Equiv.Perm I) (k : GeneralLinearGroup I L)
    (hk : ambient I L e b (qFrobeniusEquiv F L)
        (k*SourceParameterReindexR7.matrixEquiv _ I L a
          (matrix L (scalarAction L b (qFrobeniusEquiv F L)) d n lam)*k⁻¹)=
      k*SourceParameterReindexR7.matrixEquiv _ I L a
          (matrix L (scalarAction L b (qFrobeniusEquiv F L)) d n lam)*k⁻¹) :
    ∃k' : GeneralLinearGroup I L,
      k'*SourceParameterReindexR7.matrixEquiv _ I L a
          (matrix L (scalarAction L b (qFrobeniusEquiv F L)) d n lam)*k'⁻¹=
      k*SourceParameterReindexR7.matrixEquiv _ I L a
          (matrix L (scalarAction L b (qFrobeniusEquiv F L)) d n lam)*k⁻¹ ∧
      permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) b k'=
        k'*permutationUnit L (SourceStandardFrobeniusIndexR7.transfer a
          (sourcePermutation F L b d n lam)) := by
  simp only [ScalarLabelProjectiveCentralizerR6.matrix,SourceParameterReindexR7.diagonal] at hk ⊢
  cases b
  · exact SpectralCentralizerFrobeniusLangR8.linear_transporter F L I _ _
      (transferred_matching F L false d n lam I a) hLinear e k hk
  · exact SpectralCentralizerFrobeniusLangR8.graph_transporter F L I _ _
      (transferred_matching F L true d n lam I a) hLinear hUnitary e k hk

end Feit.ScalarLabelSpectralTransportR8
