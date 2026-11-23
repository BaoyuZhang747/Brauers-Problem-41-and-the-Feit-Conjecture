import Feit.SourceConjugateRootDataR7
import Feit.SubgroupPowerLangAdjustmentR7

/-! SAME-source norm adjustment and actual original finite SL/SU conjugator.
Subgroup power Lang and FULL defect membership are derived. All old cycle-field
and root-field Lang statements remain explicit. The final semidirect equality
uses the original normalized prime Frobenius root and the SAME quadratic e. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugateFiniteAdjustmentR7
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
    (tau : MulAut (image F L d n lam W h))
    (hsquare : ∀ v : image F L d n lam W h,(tau v).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p a k) v.val)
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
  have hdefect := SourceConjugateRootDataR7.Linear.defect F L d n lam p h hEquation
    a k r f ha hparity hkr hq y z hs
  have hroot : (linearRoot (Fin n) L p a k)^r=linearFrobenius F L n := by
    rw [linearRoot_power _ _ _ a k r f hparity hkr,coefficient_eq_linear F L p f hq n]
  have hLangM := lang F L d n lam W h hw hEquation hn hLang
  have hPower := SubgroupPowerLangAdjustmentR7.power_lang (linearRoot (Fin n) L p a k)
    (linearFrobenius F L n) r hroot (SpecialLinearGroup.toGL y)
    (image F L d n lam W h) tau (standardAction F L d n lam W h hw hEquation)
    hsquare (standardAction_val F L d n lam W h hw hEquation) hdefect hLangM
  exact FiniteSpecialLeftAdjustmentR7.linear_adjustment P F L p hP n hn
    a k r f ha hk hparity hkr hq y (image F L d n lam W h)
    (SourceConjugateRootDataR7.Linear.image_det F L d n lam h) tau hsquare hdefect hPower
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
    (tau : MulAut (image F L d n lam W h))
    (hsquare : ∀ v : image F L d n lam W h,(tau v).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*unitaryRoot (Fin n) L p k) v.val)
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
  have hdefect := SourceConjugateRootDataR7.Unitary.defect F L d n lam p h hEquation
    k r f hparity hkr hq y z hs
  have hroot : (unitaryRoot (Fin n) L p k)^r=StandardUnitaryFixedPointsR6.standardF F L n := by
    rw [unitaryRoot_power _ _ _ k r f hparity hkr,unitaryRoot_eq_unitary F L p f hq n]
    apply MulEquiv.ext
    intro g
    exact (StandardUnitaryFixedPointsR6.standardF_apply F L n g).symm
  have hLangM := lang F L d n lam W h hw hEquation hn hEven hOdd
  have hPower := SubgroupPowerLangAdjustmentR7.power_lang (unitaryRoot (Fin n) L p k)
    (StandardUnitaryFixedPointsR6.standardF F L n) r hroot (SpecialLinearGroup.toGL y)
    (image F L d n lam W h) tau (standardAction F L d n lam W h hw hEquation)
    hsquare (standardAction_val F L d n lam W h hw hEquation) hdefect hLangM
  exact FiniteSpecialLeftAdjustmentR7.unitary_adjustment P F L p hP K hquad e n hn
    k r f hk hparity hkr hq y (image F L d n lam W h)
    (SourceConjugateRootDataR7.Unitary.image_det F L d n lam h) tau hsquare hdefect hPower
end Unitary
end Feit.SourceConjugateFiniteAdjustmentR7
