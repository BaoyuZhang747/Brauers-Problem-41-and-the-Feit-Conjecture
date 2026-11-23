import Feit.SourceLinearMixedCompensatedSelectionR8
import Feit.SourceLinearSeriesWordWeightsR8
import Feit.SourceLinearWholeWordRecognitionR8
import Feit.SourceLinearWordCompensationR8
import Feit.ClassicalDLOriginalSelectionR7
import Feit.ClassicalDLOriginalNormalizerActionR7
import Feit.SourceLinearMixedPairedLowerActionsR7
import Feit.SourceLinearDiagonalActionsR7
import Feit.ClassicalBlockLeftCompensationR7
import Feit.SourceLinearMixedPairedActionR7

/-! ONE beta for the original arbitrary upper-series character, with signed
induction, field, bare uniqueness and actual normalizer properties, admits
corrections for EVERY original compensated optional graph/field stabilizer word.
The scalar multiplicity and actual LEFT Levi compensation are derived.
No Green/rho, supplied hc, or separate factor fixedness is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearMixedSeriesCorrectionR8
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

open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
variable (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient in
theorem exists_beta_with_corrections (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃beta : Irr M,
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : SpecialLinearGroup (Fin n) F)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (SpecialLinearGroup (Fin n) F) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (∀(g : GeneralLinearGroup (Fin n) F)(b : Bool)(k : ℕ)(tau : F≃+*F)
        (htau : ∀x,iterateFrobeniusEquiv L p k (algebraMap F L x)=algebraMap F L (tau x)),
        Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*SourceOptionalWordActionR8.linear F n b tau) chi=chi →
        ∃c : fixedTorus (scalarFrobenius F L) 1,
        ∃hc : ∀x,weight L (scalarFrobenius F L) d n lam
          (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
            weight L (scalarFrobenius F L) d n lam x,
        ∃(u : SpecialLinearGroup (Fin n) F)(l : rationalL F L d n lam hn hLang W),
          g*(SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang)⁻¹=(SpecialLinearGroup.toGL) u*l.val ∧
          Irr.automorphism (LinearMatrixConjugationR3.specialLinear l.val*(SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang)) chi=chi ∧
          Irr.automorphism ((SourceLinearDiagonalActionsR7.lowerAction F L d n lam hn hLang W hW p l)*(SourceLinearMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang)) beta=beta) := by
  obtain ⟨beta,hbeta⟩ := SourceLinearMixedCompensatedSelectionR8.exists_beta
    F L p d n lam hn hLang z hgraph psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift chi hchi
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2.1,hbeta.2.2.2.2.1,?_⟩
  intro g b k tau htau hfix
  obtain ⟨c,hc⟩ := SourceLinearSeriesWordWeightsR8.mixed_weights
    F L p d n lam hn hLang psi U hEquivariance hPartition hAmbient z hgraph b k tau htau g chi hchi hfix
  have hfixed := SourceLinearWholeWordRecognitionR8.mixed_fixed F L p d n lam hn b k c hc hLang tau htau z hgraph g chi hfix
  obtain ⟨u,l,hu,hl⟩ := SourceLinearWordCompensationR8.exists_left_correction
    F L d n lam hn hLang W hW (g*(SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang)⁻¹) (SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang) chi hfixed
  exact ⟨c,hc,u,l,hu,hl,(hbeta.2.2.2.2.2 l b k c hc).mp hl⟩

end Feit.SourceLinearMixedSeriesCorrectionR8
