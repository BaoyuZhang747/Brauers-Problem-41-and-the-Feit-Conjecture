import Feit.SourceUnitarySeriesWordWeightsR8
import Feit.SourceUnitaryRegularSourceWordR8
import Feit.StandardUnitaryRegularStabilizerR8
import Feit.SourceUnitaryRegularCharacterCoverR8

/-! Actual original outer-stabilizer generators produce literal SAME-source
regular words with full character-stabilizer image. Their multiplicity
conditions are derived from the arbitrary original upper-series character;
there is no Green association or generator covariance premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryMixedRegularGeneratorsR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open FiniteFieldFixedMatricesR3 VirtualFiberProduct
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)


variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceUnitarySimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang K hquad iK

variable [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "k0" => f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)

include hclosed hp hchar hEquivariance hPartition hAmbient hKL hPerfect hSimple hn3 hq in
theorem exists_generators (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃c1 : fixedTorus (inverseFrobenius F L) 1,∃hc1 : ∀x,weight L (inverseFrobenius F L) d n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x)=weight L (inverseFrobenius F L) d n lam x,
    ∃c2 : fixedTorus (inverseFrobenius F L) 1,∃hc2 : ∀x,weight L (inverseFrobenius F L) d n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x,
      (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k0 c1 hc1 hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad iK f)).map
        (StandardUnitaryRegularExtensionR8.action F K hquad n p)=SelectorStabilizerGeometryR2.automorphisms chi := by
  obtain ⟨_,_,_,_,_,_,⟨g,hg⟩,⟨q,hqfix⟩⟩ := StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic F K hquad n p hKL hn3 f hq chi hgraphE
  have hg' : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*SourceOptionalWordActionR8.unitary F K hquad n false (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k0)) chi=chi := by
    simpa only [SourceOptionalWordActionR8.unitary_primeWord F K hquad p n,Bool.false_eq_true,if_false,one_mul] using hg
  have hq' : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n q*SourceOptionalWordActionR8.unitary F K hquad n true (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p 0)) chi=chi := by
    simpa only [SourceOptionalWordActionR8.unitary_primeWord F K hquad p n,if_true,pow_zero,mul_one] using hqfix
  obtain ⟨c1,hc1⟩ := SourceUnitarySeriesWordWeightsR8.mixed_weights F L p d n lam hn hLang K hquad iK psi U hEquivariance hPartition hAmbient z hgraph
    false k0 (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k0) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L iK k0) g chi hchi hg'
  obtain ⟨c2,hc2⟩ := SourceUnitarySeriesWordWeightsR8.mixed_weights F L p d n lam hn hLang K hquad iK psi U hEquivariance hPartition hAmbient z hgraph
    true 0 (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p 0) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L iK 0) q chi hchi hq'
  refine ⟨c1,hc1,c2,hc2,?_⟩
  exact StandardUnitaryRegularStabilizerR8.pureGraph_image F K hquad n p hKL hn3 f hq chi hgraphE
    (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn false k0 c1 hc1 hLang K hquad iK) (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true 0 c2 hc2 hLang K hquad iK)

end Feit.SourceUnitaryMixedRegularGeneratorsR8
