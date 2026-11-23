import Feit.SourceAllPairFrobeniusDefectsR7
import Feit.SemidirectSourceExtensionR7

/-! The literal original all-pair algebraic B00/B0 carriers. Their normality
and field-power relation are derived from the original scalar source laws.
Frobenius is explicitly included in B00; no rational correcting matrix or
finite-series action is asserted here. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceAllPairExtensionR7
open Matrix MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open StandardUnitaryMatrixActionsR7 SemidirectFrobeniusRootR7

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (a*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "S" => coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph) h
local notation "F0" => FiniteClassicalLangStatementR6.linearFrobenius F L n
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

theorem field_normalizes (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam) (k : ℕ) (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    element _ (SpecialLinearGroup.toGL y) (coefficientFrobenius (Fin n) L p k)∈
      Subgroup.normalizer ((SemidirectSourceExtensionR7.B00 M GAMMA F0 (SpecialLinearGroup.toGL z)) : Set _) := by
  have hpres : ∀x,(MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) x∈M ↔ x∈M := by
    intro x
    exact ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (scalarFrobenius F L) d n lam a hgraph (Fin n)
      (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p k) false (SpecialLinearGroup.toGL y) b hy x
  have hfF : Commute (coefficientFrobenius (Fin n) L p k) F0 := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    ext i j
    change (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L (x.val i j))^(p^k)=
      FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L ((x.val i j)^(p^k))
    exact (map_pow _ _ _).symm
  exact SemidirectSourceExtensionR7.field_normalizes_B00 M (coefficientFrobenius (Fin n) L p k) GAMMA F0
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hpres (graph_commute (Fin n) L p k).symm hfF
    (SourceConjugateAllPairDefectsR7.Linear.commutator_mem F L d n lam h a hgraph (iterateFrobeniusEquiv L p k) y z b c hy hz)
    (SourceAllPairFrobeniusDefectsR7.Linear.commutator_mem F L d n lam h a hgraph hEquation (iterateFrobeniusEquiv L p k) false y b hy)

theorem carrier_normal (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam) (k : ℕ) (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    ((SemidirectSourceExtensionR7.B00 M GAMMA F0 (SpecialLinearGroup.toGL z)).subgroupOf
      (SemidirectSourceExtensionR7.B0 M (coefficientFrobenius (Fin n) L p k) GAMMA F0
        (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))).Normal :=
  TwoStepWordExtensionR7.middle_normal _ _ _ _
    (field_normalizes F L d n lam h a hgraph p hEquation k y z b c hy hz)

theorem power_mem (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (k r f : ℕ) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    (element _ (SpecialLinearGroup.toGL y) (coefficientFrobenius (Fin n) L p k))^r∈
      SemidirectSourceExtensionR7.B00 M GAMMA F0 (SpecialLinearGroup.toGL z) := by
  have hr : (coefficientFrobenius (Fin n) L p k)^r=F0 := by
    rw [coefficient_power,hkr,MatrixFrobeniusFiniteFieldR6.coefficient_eq_linear F L p f hq]
  exact SemidirectSourceExtensionR7.linear_power_mem M _ GAMMA F0 (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) r hr
    (SourceConjugateAllPairDefectsR7.Linear.field_power_mem F L d n lam h a hgraph p hEquation k r f hkr hq y b hy)
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (a*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "S" => coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph) h
local notation "F0" => StandardUnitaryFixedPointsR6.standardF F L n
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

theorem field_normalizes (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (k : ℕ) (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    element _ (SpecialLinearGroup.toGL y) (coefficientFrobenius (Fin n) L p k)∈
      Subgroup.normalizer ((SemidirectSourceExtensionR7.B00 M GAMMA F0 (SpecialLinearGroup.toGL z)) : Set _) := by
  have hpres : ∀x,(MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) x∈M ↔ x∈M := by
    intro x
    exact ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (inverseFrobenius F L) d n lam a hgraph (Fin n)
      (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p k) false (SpecialLinearGroup.toGL y) b hy x
  have hfF : Commute (coefficientFrobenius (Fin n) L p k) F0 := by
    apply MulEquiv.ext
    intro x
    exact (StandardUnitaryMatrixActionsR7.standardF_action_commute L F n (iterateFrobeniusEquiv L p k) false x).symm
  exact SemidirectSourceExtensionR7.field_normalizes_B00 M (coefficientFrobenius (Fin n) L p k) GAMMA F0
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hpres (graph_commute (Fin n) L p k).symm hfF
    (SourceConjugateAllPairDefectsR7.Unitary.commutator_mem F L d n lam h a hgraph (iterateFrobeniusEquiv L p k) y z b c hy hz)
    (SourceAllPairFrobeniusDefectsR7.Unitary.commutator_mem F L d n lam h a hgraph hEquation (iterateFrobeniusEquiv L p k) false y b hy)

theorem carrier_normal (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (k : ℕ) (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    ((SemidirectSourceExtensionR7.B00 M GAMMA F0 (SpecialLinearGroup.toGL z)).subgroupOf
      (SemidirectSourceExtensionR7.B0 M (coefficientFrobenius (Fin n) L p k) GAMMA F0
        (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))).Normal :=
  TwoStepWordExtensionR7.middle_normal _ _ _ _
    (field_normalizes F L d n lam h a hgraph p hEquation k y z b c hy hz)

theorem power_mem (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (k r f : ℕ) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    (element _ (SpecialLinearGroup.toGL y) (coefficientFrobenius (Fin n) L p k))^r∈
      SemidirectSourceExtensionR7.B00 M GAMMA F0 (SpecialLinearGroup.toGL z) := by
  have hr : (coefficientFrobenius (Fin n) L p k)^r=GAMMA*F0 := by
    rw [coefficient_power,hkr]
    have hF : F0=FiniteClassicalLangStatementR6.unitaryFrobenius F L n := by
      apply MulEquiv.ext
      intro x
      exact StandardUnitaryFixedPointsR6.standardF_apply F L n x
    rw [hF,←MatrixFrobeniusFiniteFieldR6.unitaryRoot_eq_unitary F L p f hq n]
    change coefficientFrobenius (Fin n) L p f=GAMMA*(GAMMA*coefficientFrobenius (Fin n) L p f)
    rw [←mul_assoc,←pow_two,graph_square,one_mul]
  exact SemidirectSourceExtensionR7.unitary_power_mem M _ GAMMA F0 (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) r hr
    (SourceConjugateAllPairDefectsR7.Unitary.field_power_graph_mem F L d n lam h a hgraph p hEquation k r f hkr hq y z b c hy hz)
end Unitary

end Feit.SourceAllPairExtensionR7
