import Feit.SourceLinearRationalAlgebraR7
import Feit.SourceUnitaryLangDescentR6

/-! The original Frobenius index permutation, transported by the SAME original
index equivalence, is the literal permutation underlying the existing standard
permutation matrix. Equality of weight fibers and the SAME chosen Lang equation
are transported explicitly. No descent or new Lang premise is introduced. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceStandardFrobeniusIndexR7
open Matrix MatrixPermutationConjugationR3

def transfer {I J : Type*} (a : I ≃ J) (e : Equiv.Perm I) : Equiv.Perm J :=
  (a.symm.trans e).trans a

theorem transfer_apply {I J : Type*} (a : I ≃ J) (e : Equiv.Perm I) (j : J) :
    transfer a e j = a (e (a.symm j)) := rfl

theorem transfer_index {I J : Type*} (a : I ≃ J) (e : Equiv.Perm I) (i : I) :
    transfer a e (a i) = a (e i) := by
  simp only [transfer_apply, Equiv.symm_apply_apply]

theorem reindex_permutationUnit {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (R : Type*) [Semiring R]
    (a : I ≃ J) (e : Equiv.Perm I) :
    Units.mapEquiv (Matrix.reindexRingEquiv R a).toMulEquiv (permutationUnit R e) =
      permutationUnit R (transfer a e) := by
  apply Units.ext
  funext i j
  obtain ⟨i,rfl⟩ := a.surjective i
  obtain ⟨j,rfl⟩ := a.surjective j
  change (permutationUnit R e).val (a.symm (a i)) (a.symm (a j)) = _
  simp only [Equiv.symm_apply_apply, permutationUnit_apply]
  change (if e.symm i=j then (1:R) else 0) =
    (if a (e.symm (a.symm (a i)))=a j then 1 else 0)
  simp only [Equiv.symm_apply_apply, a.injective.eq_iff]

theorem transfer_fibers {I J : Type*} (a : I ≃ J) (e : Equiv.Perm I)
    (w : I → ℤ) (hw : ∀ i j, w (e i)=w (e j) ↔ w i=w j) (i j : J) :
    (w ∘ a.symm) (transfer a e i) = (w ∘ a.symm) (transfer a e j) ↔
      (w ∘ a.symm) i = (w ∘ a.symm) j := by
  simpa only [Function.comp_apply, transfer_apply, Equiv.symm_apply_apply] using
    hw (a.symm i) (a.symm j)

namespace Linear
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFixedReindexR6 SourceLinearFrobeniusCentralizerR6
open SourceLinearLangChoiceR6 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

def standardIndex : Equiv.Perm (Fin n) :=
  transfer (indexEquiv F L d n lam) (frobeniusIndex F L d n lam)

theorem standardIndex_index (i : Index L (scalarFrobenius F L) d n lam) :
    standardIndex F L d n lam (indexEquiv F L d n lam i) =
      indexEquiv F L d n lam (frobeniusIndex F L d n lam i) :=
  transfer_index _ _ i

theorem permutation_eq : permutation F L d n lam =
    permutationUnit L (standardIndex F L d n lam) :=
  reindex_permutationUnit L (indexEquiv F L d n lam) (frobeniusIndex F L d n lam)

theorem standardWeights_fibers [IsAlgClosed L]
    (w : Index L (scalarFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j, w (frobeniusIndex F L d n lam i)=w (frobeniusIndex F L d n lam j) ↔ w i=w j)
    (i j : Fin n) :
    SourceLinearRationalAlgebraR7.standardWeights F L d n lam w (standardIndex F L d n lam i) =
      SourceLinearRationalAlgebraR7.standardWeights F L d n lam w (standardIndex F L d n lam j) ↔
    SourceLinearRationalAlgebraR7.standardWeights F L d n lam w i =
      SourceLinearRationalAlgebraR7.standardWeights F L d n lam w j :=
  transfer_fibers (indexEquiv F L d n lam) (frobeniusIndex F L d n lam) w hw i j

theorem conjugator_coefficients [IsAlgClosed L] (hn : 0<n) (hLang : LinearStatement F L) :
    MatrixGraphFrobeniusR3.coefficients (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L)
      (conjugator F L d n lam hn hLang) =
      conjugator F L d n lam hn hLang * permutationUnit L (standardIndex F L d n lam) := by
  have ht := InnerTwistFixedCoordinatesR6.solution_equation
    (linearFrobenius F L n) (permutation F L d n lam)
    (conjugator F L d n lam hn hLang) (conjugator_spec F L d n lam hn hLang)
  rw [permutation_eq F L d n lam] at ht
  exact ht

end Linear

namespace Unitary
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFixedReindexR6 SourceUnitaryFrobeniusCentralizerR6
open SourceUnitaryLangDescentR6 StandardUnitaryFixedPointsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

def standardIndex : Equiv.Perm (Fin n) :=
  transfer (indexEquiv F L d n lam) (frobeniusIndex F L d n lam)

theorem standardIndex_index (i : Index L (inverseFrobenius F L) d n lam) :
    standardIndex F L d n lam (indexEquiv F L d n lam i) =
      indexEquiv F L d n lam (frobeniusIndex F L d n lam i) :=
  transfer_index _ _ i

theorem permutation_eq : permutation F L d n lam =
    permutationUnit L (standardIndex F L d n lam) :=
  reindex_permutationUnit L (indexEquiv F L d n lam) (frobeniusIndex F L d n lam)

theorem standardWeights_fibers
    (w : Index L (inverseFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j, w (frobeniusIndex F L d n lam i)=w (frobeniusIndex F L d n lam j) ↔ w i=w j)
    (i j : Fin n) :
    (w ∘ (indexEquiv F L d n lam).symm) (standardIndex F L d n lam i) =
      (w ∘ (indexEquiv F L d n lam).symm) (standardIndex F L d n lam j) ↔
    (w ∘ (indexEquiv F L d n lam).symm) i = (w ∘ (indexEquiv F L d n lam).symm) j :=
  transfer_fibers (indexEquiv F L d n lam) (frobeniusIndex F L d n lam) w hw i j

theorem solution_standardF [IsAlgClosed L] (hn : 0<n)
    (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L) :
    standardF F L n (solution F L d n lam hn hLang) =
      solution F L d n lam hn hLang * permutationUnit L (standardIndex F L d n lam) := by
  have ht := InnerTwistFixedCoordinatesR6.solution_equation
    (standardF F L n) (permutation F L d n lam)
    (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang)
  rw [permutation_eq F L d n lam] at ht
  exact ht

end Unitary
end Feit.SourceStandardFrobeniusIndexR7
