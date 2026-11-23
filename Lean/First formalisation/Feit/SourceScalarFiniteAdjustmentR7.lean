import Feit.SourceConjugateFiniteAdjustmentR7
import Feit.SourceConjugateActionRestrictionR7

/-! Scalar source stabilization constructs the actual SAME-h subgroup action;
no tau or inclusion-square premise remains in finite norm adjustment. All old
cycle/root-field Lang inputs and the exact full semidirect equality are retained. -/
noncomputable section
open scoped Classical
namespace Feit.SourceScalarFiniteAdjustmentR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CorrectedAutomorphismNormR6
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6 MatrixFrobeniusFiniteFieldR6
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6 FiniteFieldFixedMatricesR3
open WeightCycleProductCoordinatesR7 SemidirectFrobeniusRootR7 CenteredStandardSpecialUnitaryR3

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (P F L : Type) [Field P] [Finite P] [Field F] [Finite F] [Field L]
  [Algebra P L] [Algebra.IsAlgebraic P L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (p : ℕ) [Fact p.Prime] [CharP L p] (hP : Nat.card P=p)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam

include hP in
theorem adjustment (hn : 0<n) (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*linearFrobenius F L n h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (a k r f : ℕ) (ha : a≤1) (hk : 0<k) (hparity : Even (a*r)) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p a k)
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))
    (hLang : ∀ o : Orbits S W E hw,
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      LinearStatement (field F L (length S W E hw o)) L)
    : letI : Finite (field P L k) := finite P L k hk
      letI : Algebra.IsAlgebraic (field P L k) L :=
        Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
      (if a=0 then LinearStatement (field P L k) L else UnitaryStatement (field P L k) L) →
      ∃ (l : image F L d n lam W h) (v : SpecialLinearGroup (Fin n) F),
        orderedNorm (linearRoot (Fin n) L p a k) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
        linearFrobenius F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
        (element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p a k))^r=
          element _ 1 (linearFrobenius F L n) ∧
        element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1*element _ 1 (linearRoot (Fin n) L p a k)*
          (element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1)⁻¹=element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p a k) := by
  have heq : StandardUnitaryMatrixActionsR7.matrixAction L (I:=Fin n)
      (iterateFrobeniusEquiv L p k) (decide (a=1))=linearRoot (Fin n) L p a k := by
    have cases : a=0 ∨ a=1 := by omega
    rcases cases with rfl | rfl <;>
      simp [StandardUnitaryMatrixActionsR7.matrixAction,linearRoot,coefficientFrobenius]
  have hs' : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj (1:GeneralLinearGroup (Fin n) L)*
      StandardUnitaryMatrixActionsR7.matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) (decide (a=1))))
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam) := by
    simpa only [heq,map_one,one_mul] using hs
  obtain ⟨tau,hsquare⟩ := SourceConjugateActionRestrictionR7.Linear.exists_restriction
    F L d n lam h (iterateFrobeniusEquiv L p k) (decide (a=1)) 1 y z hs'
  have hsquare' : ∀ v : image F L d n lam W h,(tau v).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p a k) v.val := by
    simpa only [heq,map_one,one_mul] using hsquare
  exact SourceConjugateFiniteAdjustmentR7.Linear.adjustment P F L d n lam p hP hn h hEquation
    a k r f ha hk hparity hkr hq y z hs tau hsquare' hLang
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (P F L : Type) [Field P] [Finite P] [Field F] [Finite F] [Field L]
  [Algebra P L] [Algebra.IsAlgebraic P L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (p : ℕ) [Fact p.Prime] [CharP L p] (hP : Nat.card P=p)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam
variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

include hP in
theorem adjustment (hn : 0<n) (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*StandardUnitaryFixedPointsR6.standardF F L n h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (k r f : ℕ) (hk : 0<k) (hparity : Odd r) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*unitaryRoot (Fin n) L p k)
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))
    (hEven : ∀ o : Orbits S W E hw, Even (length S W E hw o) →
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      LinearStatement (field F L (length S W E hw o)) L)
    (hOdd : ∀ o : Orbits S W E hw, Odd (length S W E hw o) →
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      UnitaryStatement (field F L (length S W E hw o)) L)
    : letI : Finite (field P L k) := finite P L k hk
      letI : Algebra.IsAlgebraic (field P L k) L :=
        Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
      UnitaryStatement (field P L k) L →
      ∃ (l : image F L d n lam W h) (v : standardSU F K hquad n),
        orderedNorm (unitaryRoot (Fin n) L p k) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
        unitaryFrobenius F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
        (element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k))^r=
          element _ 1 (unitaryFrobenius F L n) ∧
        element _ (unitEmbedding e.toRingHom v.val) 1*element _ 1 (unitaryRoot (Fin n) L p k)*
          (element _ (unitEmbedding e.toRingHom v.val) 1)⁻¹=element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k) := by
  have heq : StandardUnitaryMatrixActionsR7.matrixAction L (I:=Fin n)
      (iterateFrobeniusEquiv L p k) true=unitaryRoot (Fin n) L p k := by
    simp [StandardUnitaryMatrixActionsR7.matrixAction,unitaryRoot,linearRoot,coefficientFrobenius]
  have hs' : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj (1:GeneralLinearGroup (Fin n) L)*
      StandardUnitaryMatrixActionsR7.matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) true))
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam) := by
    simpa only [heq,map_one,one_mul] using hs
  obtain ⟨tau,hsquare⟩ := SourceConjugateActionRestrictionR7.Unitary.exists_restriction
    F L d n lam h (iterateFrobeniusEquiv L p k) true 1 y z hs'
  have hsquare' : ∀ v : image F L d n lam W h,(tau v).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*unitaryRoot (Fin n) L p k) v.val := by
    simpa only [heq,map_one,one_mul] using hsquare
  exact SourceConjugateFiniteAdjustmentR7.Unitary.adjustment P F L d n lam p hP K hquad e hn h hEquation
    k r f hk hparity hkr hq y z hs tau hsquare' hEven hOdd
end Unitary
end Feit.SourceScalarFiniteAdjustmentR7
