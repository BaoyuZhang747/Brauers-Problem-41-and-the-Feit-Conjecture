import Feit.SourceConjugateNormDefectR7
import Feit.FiniteSpecialLeftAdjustmentR7

/-! Prime Frobenius roots and determinant-one membership for the SAME
source-coordinate subgroup. The root identities are derived from the literal
cardinality and normalized word arithmetic; no norm-defect premise is added. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugateRootDataR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CorrectedAutomorphismNormR6
open StandardUnitaryMatrixActionsR7 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open MatrixFrobeniusFiniteFieldR6 FiniteClassicalLangStatementR6

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam

theorem image_det (h : GeneralLinearGroup (Fin n) L) :
    image F L d n lam W h≤GeneralLinearGroup.det.ker := by
  rintro g ⟨a,ha,rfl⟩
  change GeneralLinearGroup.det (coordinate F L d n lam h (SpecialLinearGroup.toGL a))=1
  rw [SourceConjugateNormDefectR7.Linear.coordinate_det]
  exact Units.ext a.property

variable (p : ℕ) [Fact p.Prime] [CharP L p]

theorem defect (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*linearFrobenius F L n h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (e k r f : ℕ) (he : e≤1) (hparity : Even (e*r)) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p e k)
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)) :
    orderedNorm (linearRoot (Fin n) L p e k) (SpecialLinearGroup.toGL y) r∈image F L d n lam W h := by
  have hroot : (linearRoot (Fin n) L p e k)^r=linearFrobenius F L n := by
    rw [linearRoot_power _ _ _ e k r f hparity hkr,coefficient_eq_linear F L p f hq n]
  have hc : e=0 ∨ e=1 := by omega
  rcases hc with rfl | rfl
  · have heq : MulAut.conj (1 : GeneralLinearGroup (Fin n) L)*
        matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) false=linearRoot (Fin n) L p 0 k := by
      simp [matrixAction,linearRoot,coefficientFrobenius]
    have hv := SourceConjugateNormDefectR7.Linear.defect F L d n lam h hEquation
      (iterateFrobeniusEquiv L p k) false 1 y r (by rw [heq];exact hroot) z (by rw [heq];exact hs)
    rw [heq] at hv
    exact hv.2
  · have heq : MulAut.conj (1 : GeneralLinearGroup (Fin n) L)*
        matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) true=linearRoot (Fin n) L p 1 k := by
      simp [matrixAction,linearRoot,coefficientFrobenius]
    have hv := SourceConjugateNormDefectR7.Linear.defect F L d n lam h hEquation
      (iterateFrobeniusEquiv L p k) true 1 y r (by rw [heq];exact hroot) z (by rw [heq];exact hs)
    rw [heq] at hv
    exact hv.2
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam

theorem image_det (h : GeneralLinearGroup (Fin n) L) :
    image F L d n lam W h≤GeneralLinearGroup.det.ker := by
  rintro g ⟨a,ha,rfl⟩
  change GeneralLinearGroup.det (coordinate F L d n lam h (SpecialLinearGroup.toGL a))=1
  rw [SourceConjugateNormDefectR7.Unitary.coordinate_det]
  exact Units.ext a.property

variable (p : ℕ) [Fact p.Prime] [CharP L p]

theorem defect (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*StandardUnitaryFixedPointsR6.standardF F L n h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (k r f : ℕ) (hparity : Odd r) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*unitaryRoot (Fin n) L p k)
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)) :
    orderedNorm (unitaryRoot (Fin n) L p k) (SpecialLinearGroup.toGL y) r∈image F L d n lam W h := by
  have hroot : (unitaryRoot (Fin n) L p k)^r=StandardUnitaryFixedPointsR6.standardF F L n := by
    rw [unitaryRoot_power _ _ _ k r f hparity hkr,unitaryRoot_eq_unitary F L p f hq n]
    apply MulEquiv.ext
    intro g
    exact (StandardUnitaryFixedPointsR6.standardF_apply F L n g).symm
  have heq : MulAut.conj (1 : GeneralLinearGroup (Fin n) L)*
      matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) true=unitaryRoot (Fin n) L p k := by
    simp [matrixAction,unitaryRoot,coefficientFrobenius]
  have hv := SourceConjugateNormDefectR7.Unitary.defect F L d n lam h hEquation
    (iterateFrobeniusEquiv L p k) true 1 y r (by rw [heq];exact hroot) z (by rw [heq];exact hs)
  rw [heq] at hv
  exact hv.2
end Unitary
end Feit.SourceConjugateRootDataR7
