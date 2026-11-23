import Feit.SourceAllPairRationalActionsR7
import Feit.SourceAllPairExtensionR7
import Feit.RationalizedPairedFieldQuotientR7
import Feit.MatrixPreferredFieldImageR7

/-! The SAME all-pair source laws produce actual finite SL corrected words
and a genuine corrected-action quotient equal to the ORIGINAL field image.
Regular overgroups and pointwise character-series preservation remain separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearAllPairFiniteQuotientR7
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

local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam a hgraph


open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 EmbeddedAutomorphismPairsR7
variable (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hpure : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈
    StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "R0" => Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ h3) chi)
local notation "K0" => f/R0
local notation "J" => MatrixPrimeFinitePairsR7.Linear.embedding F L n
local notation "AA" => MatrixPrimeFinitePairsR7.Linear.coefficient F L n p K0
local notation "TT" => MatrixPrimeFinitePairsR7.Linear.graph F L n
local notation "RR" => MatrixPrimeFinitePairsR7.Linear.frobenius F L n
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

include hPerfect hSimple hq hpure in
theorem finite_quotient (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (hn : 0<n)
    (hLang : ∀ o : Orbits S W E hw,
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      LinearStatement (field F L (length S W E hw o)) L)
    (y z : SpecialLinearGroup (Fin n) L) (b c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p K0) Point=GeneralLinearGroup.scalar _ b*Point)
    (hz : (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) Point=GeneralLinearGroup.scalar _ c*Point) :
    ∃ (l m : M) (v w : SpecialLinearGroup (Fin n) F),
      J v=l.val*SpecialLinearGroup.toGL y ∧ J w=m.val*SpecialLinearGroup.toGL z ∧
      ∃ hN : ((FinitePairedWordGroupsR7.B00 J M TT w).subgroupOf (FinitePairedWordGroupsR7.B0 J M AA TT v w)).Normal,
        letI := hN
        Nonempty ((FinitePairedWordGroupsR7.B0 J M AA TT v w ⧸
          (FinitePairedWordGroupsR7.B00 J M TT w).subgroupOf (FinitePairedWordGroupsR7.B0 J M AA TT v w))≃*
          StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ h3) chi) := by
  obtain ⟨_,_,_,hkr,_,_,_,_⟩ := StandardLinearGraphPresentArithmeticR7.pureGraph_arithmetic
    F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ h3) f hq chi hpure
  obtain ⟨l,v,hv,hvF,hvM⟩ := SourceAllPairRationalActionsR7.Linear.rational_action
    F L d n lam h a hgraph hEquation hn hLang (iterateFrobeniusEquiv L p K0) false y b hy
  have hG : matrixAction L (I:=Fin n) (RingEquiv.refl L) true=GAMMA := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    ext i j
    rfl
  have hz' : (MulAut.conj (SpecialLinearGroup.toGL z)*matrixAction L (I:=Fin n) (RingEquiv.refl L) true) Point=GeneralLinearGroup.scalar _ c*Point := by
    rw [hG]
    exact hz
  obtain ⟨m,w,hwEmbed,hwF,hwM⟩ := SourceAllPairRationalActionsR7.Linear.rational_action
    F L d n lam h a hgraph hEquation hn hLang (RingEquiv.refl L) true z c hz'
  rw [hG] at hwM
  have hnOld := SourceAllPairExtensionR7.Linear.field_normalizes F L d n lam h a hgraph p hEquation K0 y z b c hy hz
  have hA := PairedSourceExtensionR7.field_normalizes J (MatrixPrimeFinitePairsR7.Linear.embedding_injective F L n)
    M AA TT RR (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hnOld
  have hpOld := SourceAllPairExtensionR7.Linear.power_mem F L d n lam h a hgraph p hEquation K0 R0 f hkr hq y z b c hy hz
  have hp := PairedSourceExtensionR7.power_mem J (MatrixPrimeFinitePairsR7.Linear.embedding_injective F L n)
    M AA TT RR (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) R0 hpOld
  let pi := MatrixPreferredFieldProjectionR7.Linear.finiteFieldProjection F n p hKL h3
  have hinner : ∀u : SpecialLinearGroup (Fin n) F,pi (MulAut.conj u)=1 := by
    intro u
    have he : MulAut.conj u=LinearMatrixConjugationR3.specialLinear (SpecialLinearGroup.toGL u) := by
      apply MulEquiv.ext
      intro x
      exact (LinearMatrixConjugationR3.specialLinear_inner u x).symm
    change StandardLinearOuterFieldProjectionR7.fieldProjection F (Fin n) p hKL _
      (StandardLinearStabilizerImageR7.projection F (Fin n) (MulAut.conj u))=1
    rw [he,StandardLinearStabilizerImageR7.conjugation_projection,map_one]
  obtain ⟨hN,he⟩ := RationalizedPairedFieldQuotientR7.quotient_equiv J
    (MatrixPrimeFinitePairsR7.Linear.embedding_injective F L n) M AA TT RR
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) l m v w hv hwEmbed rfl hwM
    (SourceAllPairFrobeniusDefectsR7.Linear.preserves_image F L d n lam h a hgraph hEquation)
    hA pi hinner (MatrixPreferredFieldProjectionR7.Linear.graph_killed F L n p hKL h3) R0
    (MatrixPreferredFieldProjectionR7.Linear.coefficient_order F L n p hKL h3 f hq chi hpure) hp
  refine ⟨l,m,v,w,hv,hwEmbed,hN,?_⟩
  letI := hN
  exact ⟨he.some.trans (MulEquiv.subgroupCongr
    (MatrixPreferredFieldImageR7.Linear.coefficient_image F L n p hKL h3 f hq chi hpure).symm)⟩

end Feit.SourceLinearAllPairFiniteQuotientR7
