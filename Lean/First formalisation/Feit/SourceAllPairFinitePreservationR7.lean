import Feit.SourceAllPairRationalActionsR7
import Feit.FinitePairedSubgroupActionsR7

/-! Every actual corrected finite B0 word preserves SAME M.comap j. The
LEFT multipliers remain algebraic; the scalar source equations and literal
embedding identities are the ones returned by original_finite_quotient. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceAllPairFinitePreservationR7
private theorem left_preserves {G : Type*} [Group G] (M : Subgroup G)
    (a : MulAut G) (y : G) (l : M)
    (ha : ∀x,(MulAut.conj y*a) x∈M ↔ x∈M) (x : G) :
    (MulAut.conj (l.val*y)*a) x∈M ↔ x∈M := by
  rw [map_mul,mul_assoc]
  change l.val*((MulAut.conj y*a) x)*l.val⁻¹∈M ↔ x∈M
  exact ((Subgroup.mem_normalizer_iff.mp (M.le_normalizer l.property) _).symm).trans (ha x)

namespace Linear
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open StandardUnitaryMatrixActionsR7 FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
open WeightCycleProductCoordinatesR7
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (a*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "Point" => coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph) h
local notation "F0" => FiniteClassicalLangStatementR6.linearFrobenius F L n

open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 EmbeddedAutomorphismPairsR7
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
local notation "J" => MatrixPrimeFinitePairsR7.Linear.embedding F L n
local notation "AA" => MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k
local notation "TT" => MatrixPrimeFinitePairsR7.Linear.graph F L n

local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

theorem B0_preserves (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) Point=GeneralLinearGroup.scalar _ b*Point)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) Point=GeneralLinearGroup.scalar _ c*Point)
    (l m : M) (v w : SpecialLinearGroup (Fin n) F)
    (hv : J v=l.val*SpecialLinearGroup.toGL y) (hw : J w=m.val*SpecialLinearGroup.toGL z) :
    FinitePairedWordGroupsR7.B0 J M AA TT v w≤BKNT.subgroupAutomorphisms ((M).comap J) := by
  have hG : matrixAction L (I:=Fin n) (RingEquiv.refl L) true=GAMMA := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    ext i j
    rfl
  have hz' : (MulAut.conj (SpecialLinearGroup.toGL z)*matrixAction L (I:=Fin n) (RingEquiv.refl L) true) Point=GeneralLinearGroup.scalar _ c*Point := by
    rw [hG]
    exact hz
  apply FinitePairedSubgroupActionsR7.B0_le
  · change ∀x,(MulAut.conj (J v)*coefficientFrobenius (Fin n) L p k) x∈M ↔ x∈M
    rw [hv]
    intro x
    apply left_preserves
    exact ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (scalarFrobenius F L) d n lam a hgraph (Fin n)
      (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p k) false (SpecialLinearGroup.toGL y) b hy
  · change ∀x,(MulAut.conj (J w)*GAMMA) x∈M ↔ x∈M
    rw [hw]
    intro x
    apply left_preserves
    rw [←hG]
    exact ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (scalarFrobenius F L) d n lam a hgraph (Fin n)
      (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h (RingEquiv.refl L) true (SpecialLinearGroup.toGL z) c hz'

end Linear
namespace Unitary
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open StandardUnitaryMatrixActionsR7 FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
open WeightCycleProductCoordinatesR7
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (a*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "Point" => coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph) h
local notation "F0" => StandardUnitaryFixedPointsR6.standardF F L n

open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 EmbeddedAutomorphismPairsR7
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K] (k : ℕ)
local notation "J" => MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n
local notation "AA" => MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k
local notation "TT" => MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n

local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

theorem B0_preserves (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k) Point=GeneralLinearGroup.scalar _ b*Point)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) Point=GeneralLinearGroup.scalar _ c*Point)
    (l m : M) (v w : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n)
    (hv : J v=l.val*SpecialLinearGroup.toGL y) (hw : J w=m.val*SpecialLinearGroup.toGL z) :
    FinitePairedWordGroupsR7.B0 J M AA TT v w≤BKNT.subgroupAutomorphisms ((M).comap J) := by
  have hG : matrixAction L (I:=Fin n) (RingEquiv.refl L) true=GAMMA := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    ext i j
    rfl
  have hz' : (MulAut.conj (SpecialLinearGroup.toGL z)*matrixAction L (I:=Fin n) (RingEquiv.refl L) true) Point=GeneralLinearGroup.scalar _ c*Point := by
    rw [hG]
    exact hz
  apply FinitePairedSubgroupActionsR7.B0_le
  · change ∀x,(MulAut.conj (J v)*coefficientFrobenius (Fin n) L p k) x∈M ↔ x∈M
    rw [hv]
    intro x
    apply left_preserves
    exact ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (inverseFrobenius F L) d n lam a hgraph (Fin n)
      (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h (iterateFrobeniusEquiv L p k) false (SpecialLinearGroup.toGL y) b hy
  · change ∀x,(MulAut.conj (J w)*GAMMA) x∈M ↔ x∈M
    rw [hw]
    intro x
    apply left_preserves
    rw [←hG]
    exact ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (inverseFrobenius F L) d n lam a hgraph (Fin n)
      (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h (RingEquiv.refl L) true (SpecialLinearGroup.toGL z) c hz'

end Unitary
end Feit.SourceAllPairFinitePreservationR7
