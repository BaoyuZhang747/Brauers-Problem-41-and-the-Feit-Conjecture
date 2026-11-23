import Feit.ClassicalDLOriginalSelectionR7
import Feit.ClassicalDLOriginalNormalizerActionR7
import Feit.SourceUnitaryMixedPairedLowerActionsR7
import Feit.SourceUnitaryDiagonalActionsR7
import Feit.ClassicalBlockLeftCompensationR7
import Feit.SourceUnitaryMixedPairedActionR7

/-! ONE original beta satisfies signed induction, bare uniqueness, field
inclusion, the actual special-normalizer criterion, and every WHOLE optional
graph/field action with LEFT compensation by the actual regular Levi.
The multiplicity identity is visible; no separate character fixedness of
its diagonal, graph or field factors is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryMixedCompensatedSelectionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct
open CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)
  (hCovariance : DLAutomorphismCommutationInput F L p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceUnitarySimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang K hquad iK
local notation "M" => rationalM F L d n lam hn hLang K hquad iK W
local notation "incl" => lower_inclusion F L d n lam hn W hW hLang K hquad iK

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem exists_beta (chi : Irr (standardSU F K hquad n))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃beta : Irr M,
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : standardSU F K hquad n)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (standardSU F K hquad n) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (∀(l : rationalL F L d n lam hn hLang K hquad iK W)(b : Bool)(k : ℕ)
        (c : fixedTorus (inverseFrobenius F L) 1)
        (hc : ∀x,weight L (inverseFrobenius F L) d n lam
          (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
            weight L (inverseFrobenius F L) d n lam x),
        Irr.automorphism ((StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val)*(SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK)) chi=chi ↔
          Irr.automorphism ((SourceUnitaryDiagonalActionsR7.lowerAction F L d n lam hn hLang K hquad iK W hW p l)*(SourceUnitaryMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK)) beta=beta) := by
  obtain ⟨beta,hbeta⟩ := ClassicalDLOriginalSelectionR7.exists_beta
    F L p psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift
    D (standardSU F K hquad n) M eN eM incl s
    (SourceUnitarySimultaneousDualR7.lower_semisimple F L p d n lam z hgraph hn)
    (SourceUnitarySimultaneousDualR7.lower_full_rational F L p d n lam z hgraph hn)
    (SourceUnitarySimultaneousDualR7.lower_full_algebraic F L p d n lam z hgraph hn) chi hchi
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2.1,?_,?_⟩
  · intro g hg
    exact ClassicalDLOriginalNormalizerActionR7.fixed_iff_mem F L D (standardSU F K hquad n) M eN eM incl
      p psi U hPartition hConjugacy hEquivariance hNormalizer hLift s
      (SourceUnitarySimultaneousDualR7.lower_semisimple F L p d n lam z hgraph hn)
      (SourceUnitarySimultaneousDualR7.lower_full_rational F L p d n lam z hgraph hn)
      (SourceUnitarySimultaneousDualR7.lower_full_algebraic F L p d n lam z hgraph hn) beta hbeta.1 g hg
  · intro l b k c hc
    let A := SourceUnitaryMixedPairedActionR7.pairedAction F L p d n lam hn z hgraph b k c hc
    let B := ClassicalBlockLeftCompensationR7.pairedAction F L D
      (SourceUnitaryRationalSupplementR7.toBlock F L d n lam hn hLang K hquad iK W l)
      (SourceUnitaryRationalSupplementR7.toBlock_mem F L d n lam hn hLang K hquad iK W hW l)
      (SourceUnitaryRationalSupplementR7.toBlock_fixed F L d n lam hn hLang K hquad iK W hW l) p A
    apply hbeta.2.2.2.2.2 B (SourceUnitaryMixedPairedActionR7.action_conjugate F L p d n lam hn z hgraph b k c hc)
      ((StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val)*(SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK))
      ((SourceUnitaryDiagonalActionsR7.lowerAction F L d n lam hn hLang K hquad iK W hW p l)*(SourceUnitaryMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK))
    · intro x
      change eN ((SourceUnitaryDiagonalActionsR7.pairedAction F L d n lam hn hLang K hquad iK W hW p l).primalAction false (A.primalAction false x))=
        (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val) (SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK (eN x))
      rw [SourceUnitaryDiagonalActionsR7.standard_action,SourceUnitaryMixedPairedLowerActionsR7.standard_action]
    · intro x
      change eM ((SourceUnitaryDiagonalActionsR7.pairedAction F L d n lam hn hLang K hquad iK W hW p l).primalAction true (A.primalAction true x))=
        SourceUnitaryDiagonalActionsR7.lowerAction F L d n lam hn hLang K hquad iK W hW p l (SourceUnitaryMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK (eM x))
      rw [SourceUnitaryDiagonalActionsR7.lower_action,SourceUnitaryMixedPairedLowerActionsR7.lower_action]

end Feit.SourceUnitaryMixedCompensatedSelectionR8
