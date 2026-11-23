import Feit.SourceAllPairActionRestrictionR7
import Feit.MatrixPrimeFrobeniusR6

/-! The literal corrected prime coefficient and graph maps restrict to the
SAME original all-pair special-centralizer image. Scalar source laws derive
these actual automorphisms and their inclusion squares. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceAllPairPreferredActionsR7
open Matrix MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6
open StandardUnitaryMatrixActionsR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (v : Lˣ)
  (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) d n lam (v*x⁻¹)=
    ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam v hgraph

theorem exists_actions (h : GeneralLinearGroup (Fin n) L)
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
    (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k)
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ b*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*(MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L)))
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ c*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)) :
    ∃ A T : MulAut (image F L d n lam W h),
      (∀x : image F L d n lam W h,(A x).val=
        (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) x.val) ∧
      (∀x : image F L d n lam W h,(T x).val=
        (MulAut.conj (SpecialLinearGroup.toGL z)*(MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L))) x.val) := by
  have hG : matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) true=(MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L)) := by
    change (MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L))*coefficientFrobenius (Fin n) L p 0=_
    rw [coefficient_zero,mul_one]
  let A := ScalarLabelAllPairConjugateRestrictionR7.restriction L (scalarFrobenius F L) d n lam v hgraph (Fin n)
    (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p k) false
    (SpecialLinearGroup.toGL y) b hy
  let T := ScalarLabelAllPairConjugateRestrictionR7.restriction L (scalarFrobenius F L) d n lam v hgraph (Fin n)
    (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p 0) true
    (SpecialLinearGroup.toGL z) c (by rw [hG];exact hz)
  refine ⟨A,T,fun x => rfl,fun x => ?_⟩
  change (MulAut.conj (SpecialLinearGroup.toGL z)*matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) true) x.val=_
  rw [hG]
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (v : Lˣ)
  (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam (v*x⁻¹)=
    ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam v hgraph

theorem exists_actions (h : GeneralLinearGroup (Fin n) L)
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
    (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k)
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ b*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*(MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L)))
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ c*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)) :
    ∃ A T : MulAut (image F L d n lam W h),
      (∀x : image F L d n lam W h,(A x).val=
        (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) x.val) ∧
      (∀x : image F L d n lam W h,(T x).val=
        (MulAut.conj (SpecialLinearGroup.toGL z)*(MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L))) x.val) := by
  have hG : matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) true=(MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L)) := by
    change (MatrixGraphFrobeniusR3.inverseTranspose (I:=Fin n) (K:=L))*coefficientFrobenius (Fin n) L p 0=_
    rw [coefficient_zero,mul_one]
  let A := ScalarLabelAllPairConjugateRestrictionR7.restriction L (inverseFrobenius F L) d n lam v hgraph (Fin n)
    (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p k) false
    (SpecialLinearGroup.toGL y) b hy
  let T := ScalarLabelAllPairConjugateRestrictionR7.restriction L (inverseFrobenius F L) d n lam v hgraph (Fin n)
    (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p 0) true
    (SpecialLinearGroup.toGL z) c (by rw [hG];exact hz)
  refine ⟨A,T,fun x => rfl,fun x => ?_⟩
  change (MulAut.conj (SpecialLinearGroup.toGL z)*matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) true) x.val=_
  rw [hG]
end Unitary

end Feit.SourceAllPairPreferredActionsR7
