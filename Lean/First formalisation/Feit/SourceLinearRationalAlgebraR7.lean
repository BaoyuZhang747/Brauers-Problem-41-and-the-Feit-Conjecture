import Feit.ConjugateWeightRationalAlgebraR7
import Feit.SourceLinearRationalWeightSubgroupR6
import Feit.WeightCentralizerReindexR6

/-! The literal rational matrix algebra has exactly the previously constructed
original GL/SL lower subgroups as its invertible and determinant-one matrices.
The original labels, index equivalence and SAME chosen Lang h are retained. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalAlgebraR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFixedReindexR6 SourceLinearLangChoiceR6 FiniteClassicalLangStatementR6
open ConjugateWeightRationalAlgebraR7 ConjugateWeightMatrixAlgebraR7

theorem centralizer_zeroGrade (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
    (w : I → ℤ) (g : GeneralLinearGroup I K) :
    g ∈ GeneralLinearWeightCentralizerR6.centralizer I w K ↔
      g ∈ WeightedZeroGradeUnitsR3.degreeZeroUnits w K := by
  rw [GeneralLinearWeightCentralizerR6.mem_centralizer]
  change (∀ i j, w i≠w j → g.val i j=0) ↔
    (∀ i j, w i-w j≠0 → g.val i j=0)
  simp only [sub_ne_zero]

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)

def standardWeights : Fin n → ℤ := w ∘ (indexEquiv F L d n lam).symm

theorem standardWeights_index (i : Index L (scalarFrobenius F L) d n lam) :
    standardWeights F L d n lam w (indexEquiv F L d n lam i) = w i := by
  simp only [standardWeights,Function.comp_apply,Equiv.symm_apply_apply]

def algebra : Subalgebra F (Matrix (Fin n) (Fin n) F) :=
  rationalAlgebra L (Fin n) (standardWeights F L d n lam w)
    (conjugator F L d n lam hn hLang) F

theorem mem_rationalL_iff (g : GeneralLinearGroup (Fin n) F) :
    g ∈ SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w ↔
      g.val ∈ algebra F L d n lam hn hLang w := by
  rw [SourceLinearRationalWeightSubgroupR6.mem_rationalL,
    SourceLinearRationalCentralizerR6.pullback_formula]
  let g0 := (conjugator F L d n lam hn hLang)⁻¹ *
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) g *
      conjugator F L d n lam hn hLang
  have ht := WeightCentralizerReindexR6.linearEquiv_mem
    (indexEquiv F L d n lam) w (standardWeights F L d n lam w)
    (standardWeights_index F L d n lam w) L ((reindexGL F L d n lam).symm g0)
  change reindexGL F L d n lam ((reindexGL F L d n lam).symm g0) ∈
    GeneralLinearWeightCentralizerR6.centralizer (Fin n) (standardWeights F L d n lam w) L ↔
      (reindexGL F L d n lam).symm g0 ∈ GeneralLinearWeightCentralizerR6.centralizer _ w L at ht
  rw [MulEquiv.apply_symm_apply] at ht
  change (reindexGL F L d n lam).symm g0 ∈ GeneralLinearWeightCentralizerR6.centralizer _ w L ↔ _
  rw [← ht]
  change g0 ∈ GeneralLinearWeightCentralizerR6.centralizer _ (standardWeights F L d n lam w) L ↔
    (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) g).val ∈
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
        (conjugator F L d n lam hn hLang)
  rw [units_mem_iff]
  exact centralizer_zeroGrade L (Fin n) (standardWeights F L d n lam w) g0

theorem mem_rationalM_iff (g : SpecialLinearGroup (Fin n) F) :
    g ∈ SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang w ↔
      g.val ∈ algebra F L d n lam hn hLang w := by
  rw [SourceLinearRationalWeightSubgroupR6.mem_rationalM,mem_rationalL_iff]
  rfl

end Feit.SourceLinearRationalAlgebraR7
