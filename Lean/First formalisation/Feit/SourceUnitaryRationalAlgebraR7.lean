import Feit.SourceStandardFrobeniusIndexR7
import Feit.SourceUnitaryRationalSubgroupR6

/-! The literal K-subalgebra defined using the SAME original quadratic
embedding and Lang matrix has exactly the original finite GU/SU lower
subgroup membership. No Frobenius stability or descent premise is needed
for this independently constructed algebra and its point comparison. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalAlgebraR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFixedReindexR6 SourceUnitaryLangDescentR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ConjugateWeightRationalAlgebraR7 ConjugateWeightMatrixAlgebraR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (hn : 0<n) (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (e : K →ₐ[F] L)

def standardWeights (w : Index L (inverseFrobenius F L) d n lam → ℤ) : Fin n → ℤ :=
  w ∘ (indexEquiv F L d n lam).symm

theorem standardWeights_index (w : Index L (inverseFrobenius F L) d n lam → ℤ)
    (i : Index L (inverseFrobenius F L) d n lam) :
    standardWeights F L d n lam w (indexEquiv F L d n lam i)=w i := by
  simp only [standardWeights,Function.comp_apply,Equiv.symm_apply_apply]

def algebra (w : Index L (inverseFrobenius F L) d n lam → ℤ) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  exact rationalAlgebra L (Fin n) (standardWeights F L d n lam w)
    (solution F L d n lam hn hLang) K

theorem mem_algebra (w : Index L (inverseFrobenius F L) d n lam → ℤ)
    (X : Matrix (Fin n) (Fin n) K) :
    X∈algebra F L d n lam hn hLang K e w ↔
      X.map e∈conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
        (solution F L d n lam hn hLang) := Iff.rfl

theorem mem_rationalL_iff (hquad : Module.finrank F K=2)
    (w : Index L (inverseFrobenius F L) d n lam → ℤ) (g : standardGU F K hquad n) :
    g∈SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w ↔
      g.val.val∈algebra F L d n lam hn hLang K e w := by
  rw [SourceUnitaryRationalSubgroupR6.mem_rationalL]
  let g0 := (solution F L d n lam hn hLang)⁻¹ *
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom g.val *
      solution F L d n lam hn hLang
  have ht := WeightCentralizerReindexR6.linearEquiv_mem
    (indexEquiv F L d n lam) w (standardWeights F L d n lam w)
    (standardWeights_index F L d n lam w) L ((reindexGL F L d n lam).symm g0)
  change reindexGL F L d n lam ((reindexGL F L d n lam).symm g0)∈
    GeneralLinearWeightCentralizerR6.centralizer (Fin n) (standardWeights F L d n lam w) L ↔
      (reindexGL F L d n lam).symm g0∈GeneralLinearWeightCentralizerR6.centralizer _ w L at ht
  rw [MulEquiv.apply_symm_apply] at ht
  change (reindexGL F L d n lam).symm g0∈GeneralLinearWeightCentralizerR6.centralizer _ w L ↔ _
  rw [← ht]
  change g0∈GeneralLinearWeightCentralizerR6.centralizer _ (standardWeights F L d n lam w) L ↔
    (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom g.val).val∈
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam w) (solution F L d n lam hn hLang)
  rw [units_mem_iff]
  exact SourceLinearRationalAlgebraR7.centralizer_zeroGrade L (Fin n) (standardWeights F L d n lam w) g0

theorem mem_rationalM_iff (hquad : Module.finrank F K=2)
    (w : Index L (inverseFrobenius F L) d n lam → ℤ) (g : standardSU F K hquad n) :
    g∈SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e w ↔
      g.val.val∈algebra F L d n lam hn hLang K e w := by
  rw [SourceUnitaryRationalSubgroupR6.mem_rationalM,mem_rationalL_iff]
  rfl

end Feit.SourceUnitaryRationalAlgebraR7
