import Feit.ClassicalDLOriginalSelectionR7
import Feit.ClassicalDLOriginalNormalizerActionR7
import Feit.SourceLinearMixedPairedLowerActionsR7
import Feit.SourceLinearDiagonalActionsR7
import Feit.ClassicalBlockLeftCompensationR7
import Feit.SourceLinearMixedPairedActionR7

/-! ONE original beta satisfies signed induction, bare uniqueness, field
inclusion, the actual special-normalizer criterion, and every WHOLE optional
graph/field action with LEFT compensation by the actual regular Levi.
The multiplicity identity is visible; no separate character fixedness of
its diagonal, graph or field factors is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearMixedCompensatedSelectionR8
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
      (∀(l : rationalL F L d n lam hn hLang W)(b : Bool)(k : ℕ)
        (c : fixedTorus (scalarFrobenius F L) 1)
        (hc : ∀x,weight L (scalarFrobenius F L) d n lam
          (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
            weight L (scalarFrobenius F L) d n lam x),
        Irr.automorphism ((LinearMatrixConjugationR3.specialLinear l.val)*(SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang)) chi=chi ↔
          Irr.automorphism ((SourceLinearDiagonalActionsR7.lowerAction F L d n lam hn hLang W hW p l)*(SourceLinearMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang)) beta=beta) := by
  obtain ⟨beta,hbeta⟩ := ClassicalDLOriginalSelectionR7.exists_beta
    F L p psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift
    D (SpecialLinearGroup (Fin n) F) M eN eM incl s
    (SourceLinearSimultaneousDualR7.lower_semisimple F L p d n lam z hgraph hn)
    (SourceLinearSimultaneousDualR7.lower_full_rational F L p d n lam z hgraph hn)
    (SourceLinearSimultaneousDualR7.lower_full_algebraic F L p d n lam z hgraph hn) chi hchi
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2.1,?_,?_⟩
  · intro g hg
    exact ClassicalDLOriginalNormalizerActionR7.fixed_iff_mem F L D (SpecialLinearGroup (Fin n) F) M eN eM incl
      p psi U hPartition hConjugacy hEquivariance hNormalizer hLift s
      (SourceLinearSimultaneousDualR7.lower_semisimple F L p d n lam z hgraph hn)
      (SourceLinearSimultaneousDualR7.lower_full_rational F L p d n lam z hgraph hn)
      (SourceLinearSimultaneousDualR7.lower_full_algebraic F L p d n lam z hgraph hn) beta hbeta.1 g hg
  · intro l b k c hc
    let A := SourceLinearMixedPairedActionR7.pairedAction F L p d n lam hn z hgraph b k c hc
    let B := ClassicalBlockLeftCompensationR7.pairedAction F L D
      (SourceLinearRationalSupplementR7.toBlock F L d n lam hn hLang W l)
      (SourceLinearRationalSupplementR7.toBlock_mem F L d n lam hn hLang W hW l)
      (SourceLinearRationalSupplementR7.toBlock_fixed F L d n lam hn hLang W hW l) p A
    apply hbeta.2.2.2.2.2 B (SourceLinearMixedPairedActionR7.action_conjugate F L p d n lam hn z hgraph b k c hc)
      ((LinearMatrixConjugationR3.specialLinear l.val)*(SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang))
      ((SourceLinearDiagonalActionsR7.lowerAction F L d n lam hn hLang W hW p l)*(SourceLinearMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang))
    · intro x
      change eN ((SourceLinearDiagonalActionsR7.pairedAction F L d n lam hn hLang W hW p l).primalAction false (A.primalAction false x))=
        (LinearMatrixConjugationR3.specialLinear l.val) (SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang (eN x))
      rw [SourceLinearDiagonalActionsR7.standard_action,SourceLinearMixedPairedLowerActionsR7.standard_action]
    · intro x
      change eM ((SourceLinearDiagonalActionsR7.pairedAction F L d n lam hn hLang W hW p l).primalAction true (A.primalAction true x))=
        SourceLinearDiagonalActionsR7.lowerAction F L d n lam hn hLang W hW p l (SourceLinearMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang (eM x))
      rw [SourceLinearDiagonalActionsR7.lower_action,SourceLinearMixedPairedLowerActionsR7.lower_action]

end Feit.SourceLinearMixedCompensatedSelectionR8
