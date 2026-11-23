import Feit.SourceLinearSeriesWordWeightsR8
import Feit.SourceLinearRegularSourceWordR8
import Feit.StandardLinearRegularStabilizerR8
import Feit.SourceLinearRegularCharacterCoverR8

/-! Actual original outer-stabilizer generators produce literal SAME-source
regular words with full character-stabilizer image. Their multiplicity
conditions are derived from the arbitrary original upper-series character;
there is no Green association or generator covariance premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearMixedRegularGeneratorsR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open FiniteFieldFixedMatricesR3 VirtualFiberProduct
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)


variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearSimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi)

include hclosed hp hchar hEquivariance hPartition hAmbient hKL hPerfect hSimple hn3 hq hgraphE in
theorem exists_generators (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃c1 : fixedTorus (scalarFrobenius F L) 1,∃hc1 : ∀x,weight L (scalarFrobenius F L) d n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x)=weight L (scalarFrobenius F L) d n lam x,
    ∃c2 : fixedTorus (scalarFrobenius F L) 1,∃hc2 : ∀x,weight L (scalarFrobenius F L) d n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x,
      (SourceLinearRegularCharacterCoverR8.A F n p chi (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k0 c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang)).map
        (StandardLinearRegularExtensionR8.action F n p)=SelectorStabilizerGeometryR2.automorphisms chi := by
  obtain ⟨_,_,_,_,_,_,⟨g,hg⟩,⟨q,hqfix⟩⟩ := StandardLinearGraphPresentArithmeticR7.pureGraph_arithmetic F (Fin n) p hKL (by simpa using hn3) f hq chi hgraphE
  have hg' : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*SourceOptionalWordActionR8.linear F n false (SourceOptionalWordActionR8.linearPrimeRing F p k0)) chi=chi := by
    simpa only [SourceOptionalWordActionR8.linear_primeWord F p n,Bool.false_eq_true,if_false,one_mul] using hg
  have hq' : Irr.automorphism (LinearMatrixConjugationR3.specialLinear q*SourceOptionalWordActionR8.linear F n true (SourceOptionalWordActionR8.linearPrimeRing F p 0)) chi=chi := by
    simpa only [SourceOptionalWordActionR8.linear_primeWord F p n,if_true,pow_zero,mul_one] using hqfix
  obtain ⟨c1,hc1⟩ := SourceLinearSeriesWordWeightsR8.mixed_weights F L p d n lam hn hLang psi U hEquivariance hPartition hAmbient z hgraph
    false k0 (SourceOptionalWordActionR8.linearPrimeRing F p k0) (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k0) g chi hchi hg'
  obtain ⟨c2,hc2⟩ := SourceLinearSeriesWordWeightsR8.mixed_weights F L p d n lam hn hLang psi U hEquivariance hPartition hAmbient z hgraph
    true 0 (SourceOptionalWordActionR8.linearPrimeRing F p 0) (SourceOptionalWordActionR8.linearPrimeRing_extension F L p 0) q chi hchi hq'
  refine ⟨c1,hc1,c2,hc2,?_⟩
  exact StandardLinearRegularStabilizerR8.pureGraph_image F n p hKL hn3 f hq chi hgraphE
    (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn false k0 c1 hc1 hLang) (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn true 0 c2 hc2 hLang)

end Feit.SourceLinearMixedRegularGeneratorsR8
