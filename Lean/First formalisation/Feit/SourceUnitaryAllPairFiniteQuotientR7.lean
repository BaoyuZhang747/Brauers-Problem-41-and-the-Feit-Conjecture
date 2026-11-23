import Feit.SourceAllPairRationalActionsR7
import Feit.SourceAllPairExtensionR7
import Feit.RationalizedPairedFieldQuotientR7
import Feit.MatrixPreferredFieldImageR7

/-! The SAME all-pair source laws produce actual finite SU corrected words
and a genuine corrected-action quotient equal to the ORIGINAL field image.
Regular overgroups and pointwise character-series preservation remain separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryAllPairFiniteQuotientR7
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

local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam a hgraph


open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 EmbeddedAutomorphismPairsR7
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n))
  (hpure : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈
    StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "R0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hpure)
local notation "K0" => f/R0
local notation "J" => MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n
local notation "AA" => MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p K0
local notation "TT" => MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n
local notation "RR" => MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

include hPerfect hSimple hq hpure hKL h3 in
theorem finite_quotient
    (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (hn : 0<n)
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
    (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p K0) Point=GeneralLinearGroup.scalar _ b*Point)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) Point=GeneralLinearGroup.scalar _ c*Point) :
    ∃ (l m : M) (v w : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n),
      J v=l.val*SpecialLinearGroup.toGL y ∧ J w=m.val*SpecialLinearGroup.toGL z ∧
      ∃ hN : ((FinitePairedWordGroupsR7.B00 J M TT w).subgroupOf (FinitePairedWordGroupsR7.B0 J M AA TT v w)).Normal,
        letI := hN
        Nonempty ((FinitePairedWordGroupsR7.B0 J M AA TT v w ⧸
          (FinitePairedWordGroupsR7.B00 J M TT w).subgroupOf (FinitePairedWordGroupsR7.B0 J M AA TT v w))≃*
          StandardUnitaryOuterFieldProjectionR7.fieldImage F K hquad n chi) := by
  obtain ⟨_,_,_,hkr,_,_,_,_⟩ := StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic
    F K hquad n p hKL h3 f hq chi hpure
  obtain ⟨l,v,hv,hvF,hvM⟩ := SourceAllPairRationalActionsR7.Unitary.rational_action
    F L d n lam h a hgraph K hquad e hEquation hn hEven hOdd (iterateFrobeniusEquiv L p K0) false y b hy
  have hG : matrixAction L (I:=Fin n) (RingEquiv.refl L) true=GAMMA := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    ext i j
    rfl
  have hz' : (MulAut.conj (SpecialLinearGroup.toGL z)*matrixAction L (I:=Fin n) (RingEquiv.refl L) true) Point=GeneralLinearGroup.scalar _ c*Point := by
    rw [hG]
    exact hz
  obtain ⟨m,w,hwEmbed,hwF,hwM⟩ := SourceAllPairRationalActionsR7.Unitary.rational_action
    F L d n lam h a hgraph K hquad e hEquation hn hEven hOdd (RingEquiv.refl L) true z c hz'
  rw [hG] at hwM
  have hnOld := SourceAllPairExtensionR7.Unitary.field_normalizes F L d n lam h a hgraph p hEquation K0 y z b c hy hz
  have hA := PairedSourceExtensionR7.field_normalizes J (MatrixPrimeFinitePairsR7.Unitary.embedding_injective F K L hquad e n)
    M AA TT RR (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hnOld
  have hpOld := SourceAllPairExtensionR7.Unitary.power_mem F L d n lam h a hgraph p hEquation K0 R0 f hkr hq y z b c hy hz
  have hp := PairedSourceExtensionR7.power_mem J (MatrixPrimeFinitePairsR7.Unitary.embedding_injective F K L hquad e n)
    M AA TT RR (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) R0 hpOld
  let pi := MatrixPreferredFieldProjectionR7.Unitary.finiteFieldProjection F K hquad n
  have hinner : ∀u : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n,pi (MulAut.conj u)=1 := by
    intro u
    have he : MulAut.conj u=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n
        (CenteredStandardSpecialUnitaryR3.toGU F K hquad n u) := by
      apply MulEquiv.ext
      intro x
      apply Subtype.ext
      rfl
    change StandardUnitaryOuterFieldProjectionR7.fieldProjection F K hquad n
      (SourceUnitaryActionOuterR7.projection F K hquad n (MulAut.conj u))=1
    rw [he,SourceUnitaryActionOuterR7.conjugation_projection,map_one]
  obtain ⟨hN,he⟩ := RationalizedPairedFieldQuotientR7.quotient_equiv J
    (MatrixPrimeFinitePairsR7.Unitary.embedding_injective F K L hquad e n) M AA TT RR
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) l m v w hv hwEmbed rfl hwM
    (SourceAllPairFrobeniusDefectsR7.Unitary.preserves_image F L d n lam h a hgraph hEquation)
    hA pi hinner (MatrixPreferredFieldProjectionR7.Unitary.graph_killed F K L hquad e n) R0
    (MatrixPreferredFieldProjectionR7.Unitary.coefficient_order F K L hquad e n p hKL h3 f hq chi hpure) hp
  refine ⟨l,m,v,w,hv,hwEmbed,hN,?_⟩
  letI := hN
  exact ⟨he.some.trans (MulEquiv.subgroupCongr
    (MatrixPreferredFieldImageR7.Unitary.coefficient_image F K L hquad e n p hKL h3 f hq chi hpure).symm)⟩

end Feit.SourceUnitaryAllPairFiniteQuotientR7
