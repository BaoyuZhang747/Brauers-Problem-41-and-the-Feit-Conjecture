import Feit.SourceConjugateAllPairImageR7
import Feit.MatrixFrobeniusFiniteFieldR6

/-! Actual graph squares, graph/field commutators and prime-field powers have
full defects in the SAME original all-pair special-centralizer image. The
scalar source laws are explicit; all scalar/determinant covariance, preferred
word relations and image containment are proved. No rationality or series
normalizer is assumed for the corrections. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugateAllPairDefectsR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixFrobeniusScalarTorusR6
open StandardMatrixFixedDeterminantR6 CorrectedAutomorphismNormR6
open ProjectiveSourceNormDefectR7 ProjectiveCorrectedWordDefectsR7

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (a*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "S" => coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph) h
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

theorem graph_square_mem (z : SpecialLinearGroup (Fin n) L) (b : Lˣ)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ b*S) :
    SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL z)∈M := by
  have hp := norm_conjugates (Fin n) L GAMMA 1 (MulEquiv.inv Lˣ)
    (graph_scalar (Fin n) L) 2 (graph_square (Fin n) L) S (SpecialLinearGroup.toGL z) b rfl hz
  have hd := norm_det_one (Fin n) L GAMMA (MulEquiv.inv Lˣ)
    (inverseTranspose_det L (Fin n)) (SpecialLinearGroup.toGL z) (Units.ext z.property) 2
  apply SourceConjugateAllPairImageR7.Linear.mem_of_scalar F L d n lam h a hgraph _ 1
  · simpa [orderedNorm] using hp
  · simpa [orderedNorm] using hd

theorem commutator_mem (sigma : L≃+*L) (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*MatrixGraphFrobeniusR3.coefficients (I:=Fin n) sigma) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    SpecialLinearGroup.toGL y*coefficients sigma (SpecialLinearGroup.toGL z)*
      (SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL y))⁻¹∈M := by
  have hc : Commute (coefficients sigma (I:=Fin n)) GAMMA := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    rfl
  apply SourceConjugateAllPairImageR7.Linear.mem_of_scalar F L d n lam h a hgraph _ _
  · exact commutator_scalar (Fin n) L (coefficients sigma) GAMMA
      (scalarCoefficients L sigma) (MulEquiv.inv Lˣ)
      (coefficients_scalar (Fin n) L sigma) (graph_scalar (Fin n) L) hc
      S (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) b c hy hz
  · exact ProjectiveCorrectedWordSpecialR7.commutator_det (Fin n) L
      (coefficients sigma) GAMMA (scalarCoefficients L sigma) (MulEquiv.inv Lˣ)
      (coefficients_det L (Fin n) sigma) (inverseTranspose_det L (Fin n)) y z

variable (p : ℕ) [Fact p.Prime] [CharP L p]

theorem field_power_mem
    (hEquation : h⁻¹*FiniteClassicalLangStatementR6.linearFrobenius F L n h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (k r f : ℕ) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y : SpecialLinearGroup (Fin n) L) (b : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=
      GeneralLinearGroup.scalar _ b*S) :
    orderedNorm (coefficientFrobenius (Fin n) L p k) (SpecialLinearGroup.toGL y) r∈M := by
  have hr : (coefficientFrobenius (Fin n) L p k)^r=FiniteClassicalLangStatementR6.linearFrobenius F L n := by
    rw [coefficient_power,hkr,MatrixFrobeniusFiniteFieldR6.coefficient_eq_linear F L p f hq]
  have hfixed := SourceConjugateNormDefectR7.Linear.coordinate_source_fixed F L d n lam h hEquation
  apply SourceConjugateAllPairImageR7.Linear.mem_of_scalar F L d n lam h a hgraph _ _
  · exact norm_conjugates (Fin n) L (coefficientFrobenius (Fin n) L p k) _
      (scalarCoefficients L (iterateFrobeniusEquiv L p k))
      (coefficients_scalar (Fin n) L _) r hr S (SpecialLinearGroup.toGL y) b hfixed hy
  · exact norm_det_one (Fin n) L (coefficientFrobenius (Fin n) L p k)
      (scalarCoefficients L (iterateFrobeniusEquiv L p k)) (coefficients_det L (Fin n) _)
      (SpecialLinearGroup.toGL y) (Units.ext y.property) r
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (a*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "S" => coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph) h
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

theorem graph_square_mem (z : SpecialLinearGroup (Fin n) L) (b : Lˣ)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ b*S) :
    SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL z)∈M := by
  have hp := norm_conjugates (Fin n) L GAMMA 1 (MulEquiv.inv Lˣ)
    (graph_scalar (Fin n) L) 2 (graph_square (Fin n) L) S (SpecialLinearGroup.toGL z) b rfl hz
  have hd := norm_det_one (Fin n) L GAMMA (MulEquiv.inv Lˣ)
    (inverseTranspose_det L (Fin n)) (SpecialLinearGroup.toGL z) (Units.ext z.property) 2
  apply SourceConjugateAllPairImageR7.Unitary.mem_of_scalar F L d n lam h a hgraph _ 1
  · simpa [orderedNorm] using hp
  · simpa [orderedNorm] using hd

theorem commutator_mem (sigma : L≃+*L) (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*MatrixGraphFrobeniusR3.coefficients (I:=Fin n) sigma) S=GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    SpecialLinearGroup.toGL y*coefficients sigma (SpecialLinearGroup.toGL z)*
      (SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL y))⁻¹∈M := by
  have hc : Commute (coefficients sigma (I:=Fin n)) GAMMA := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    rfl
  apply SourceConjugateAllPairImageR7.Unitary.mem_of_scalar F L d n lam h a hgraph _ _
  · exact commutator_scalar (Fin n) L (coefficients sigma) GAMMA
      (scalarCoefficients L sigma) (MulEquiv.inv Lˣ)
      (coefficients_scalar (Fin n) L sigma) (graph_scalar (Fin n) L) hc
      S (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) b c hy hz
  · exact ProjectiveCorrectedWordSpecialR7.commutator_det (Fin n) L
      (coefficients sigma) GAMMA (scalarCoefficients L sigma) (MulEquiv.inv Lˣ)
      (coefficients_det L (Fin n) sigma) (inverseTranspose_det L (Fin n)) y z

variable (p : ℕ) [Fact p.Prime] [CharP L p]

theorem field_power_graph_mem
    (hEquation : h⁻¹*StandardUnitaryFixedPointsR6.standardF F L n h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (k r f : ℕ) (hkr : k*r=f) (hq : Nat.card F=p^f)
    (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) S=
      GeneralLinearGroup.scalar _ b*S)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c*S) :
    orderedNorm (coefficientFrobenius (Fin n) L p k) (SpecialLinearGroup.toGL y) r*
      (SpecialLinearGroup.toGL z)⁻¹∈M := by
  have hr : (coefficientFrobenius (Fin n) L p k)^r=GAMMA*StandardUnitaryFixedPointsR6.standardF F L n := by
    rw [coefficient_power,hkr]
    have hF : StandardUnitaryFixedPointsR6.standardF F L n=FiniteClassicalLangStatementR6.unitaryFrobenius F L n := by
      apply MulEquiv.ext
      intro x
      exact StandardUnitaryFixedPointsR6.standardF_apply F L n x
    rw [hF]
    rw [←MatrixFrobeniusFiniteFieldR6.unitaryRoot_eq_unitary F L p f hq n]
    change coefficientFrobenius (Fin n) L p f=GAMMA*(GAMMA*coefficientFrobenius (Fin n) L p f)
    rw [←mul_assoc,←pow_two,graph_square,one_mul]
  have hfixed := SourceConjugateNormDefectR7.Unitary.coordinate_source_fixed F L d n lam h hEquation
  apply SourceConjugateAllPairImageR7.Unitary.mem_of_scalar F L d n lam h a hgraph _ _
  · exact power_compare_scalar (Fin n) L (coefficientFrobenius (Fin n) L p k) GAMMA _
      (scalarCoefficients L (iterateFrobeniusEquiv L p k)) (coefficients_scalar (Fin n) L _)
      S (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) b c r hr hfixed hy hz
  · exact ProjectiveCorrectedWordSpecialR7.power_compare_det (Fin n) L
      (coefficientFrobenius (Fin n) L p k) (scalarCoefficients L (iterateFrobeniusEquiv L p k))
      (coefficients_det L (Fin n) _) y z r
end Unitary
end Feit.SourceConjugateAllPairDefectsR7
