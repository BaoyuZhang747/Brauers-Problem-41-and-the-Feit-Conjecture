import Feit.ClassicalDLOriginalSelectionR7
import Feit.ClassicalDLOriginalNormalizerActionR7
import Feit.SourceLinearPairedConjugacyR7
import Feit.SourceLinearPairedLowerActionsR7

/-! ONE constructed original lower parameter and ONE original beta have
signed induction, bare uniqueness, field inclusion, actual determinant-one
normalizer and graph/field stabilizer conclusions simultaneously. Actual
generator conjugacy and subgroup restriction squares are derived upstream. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSimultaneousSelectionR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct


variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)
  (hCovariance : DLAutomorphismCommutationInput F L p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearSimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang 
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang 
local notation "M" => rationalM F L d n lam hn hLang  W
local notation "incl" => lower_inclusion F L d n lam hn W hW hLang 

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem exists_beta (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃beta : Irr M,
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : SpecialLinearGroup (Fin n) F)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (SpecialLinearGroup (Fin n) F) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (Irr.automorphism (graphSpecial F L d n lam hn hLang  z hgraph) chi=chi ↔
        Irr.automorphism (SourceLinearPairedLowerActionsR7.graphLower F L d n lam hn hLang  z hgraph p) beta=beta) ∧
      (∀(k : ℕ)(c : fixedTorus (scalarFrobenius F L) 1)
        (hfield : ∀x,weight L (scalarFrobenius F L) d n lam
          (c.val*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x),
        Irr.automorphism (fieldSpecial F L d n lam hn hLang  (iterateFrobeniusEquiv L p k) c hfield) chi=chi ↔
          Irr.automorphism (SourceLinearPairedLowerActionsR7.fieldLower F L d n lam hn hLang  z hgraph p k c hfield) beta=beta) := by
  obtain ⟨beta,hbeta⟩ := ClassicalDLOriginalSelectionR7.exists_beta
    F L p psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift
    D (SpecialLinearGroup (Fin n) F) M eN eM incl s
    (SourceLinearSimultaneousDualR7.lower_semisimple F L p d n lam z hgraph hn)
    (SourceLinearSimultaneousDualR7.lower_full_rational F L p d n lam z hgraph hn)
    (SourceLinearSimultaneousDualR7.lower_full_algebraic F L p d n lam z hgraph hn) chi hchi
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2.1,?_,?_,?_⟩
  · intro g hg
    exact ClassicalDLOriginalNormalizerActionR7.fixed_iff_mem F L D (SpecialLinearGroup (Fin n) F) M eN eM incl
      p psi U hPartition hConjugacy hEquivariance hNormalizer hLift s
      (SourceLinearSimultaneousDualR7.lower_semisimple F L p d n lam z hgraph hn)
      (SourceLinearSimultaneousDualR7.lower_full_rational F L p d n lam z hgraph hn)
      (SourceLinearSimultaneousDualR7.lower_full_algebraic F L p d n lam z hgraph hn) beta hbeta.1 g hg
  · exact hbeta.2.2.2.2.2 (SourceLinearPairedGraphActionR7.pairedAction F L d n lam hn z hgraph p)
      (SourceLinearPairedConjugacyR7.graph_conjugate F L p d n lam z hgraph hn)
      (graphSpecial F L d n lam hn hLang  z hgraph)
      (SourceLinearPairedLowerActionsR7.graphLower F L d n lam hn hLang  z hgraph p)
      (SourceLinearPairedGraphActionR7.standard_action F L d n lam hn z hgraph hLang p)
      (SourceLinearPairedLowerActionsR7.graph_standard_action F L d n lam hn hLang  z hgraph p)
  · intro k c hfield
    exact hbeta.2.2.2.2.2 (SourceLinearPairedFieldActionR7.pairedAction F L d n lam hn z.val hgraph p k c hfield)
      (SourceLinearPairedConjugacyR7.field_conjugate F L p d n lam z hgraph hn k c hfield)
      (fieldSpecial F L d n lam hn hLang  (iterateFrobeniusEquiv L p k) c hfield)
      (SourceLinearPairedLowerActionsR7.fieldLower F L d n lam hn hLang  z hgraph p k c hfield)
      (SourceLinearPairedFieldActionR7.standard_action F L d n lam hn z.val hgraph p k c hfield hLang )
      (SourceLinearPairedLowerActionsR7.field_standard_action F L d n lam hn hLang  z hgraph p k c hfield)

end Feit.SourceLinearSimultaneousSelectionR7
