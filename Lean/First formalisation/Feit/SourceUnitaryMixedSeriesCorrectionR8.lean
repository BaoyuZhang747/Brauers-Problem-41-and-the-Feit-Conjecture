import Feit.SourceUnitaryMixedCompensatedSelectionR8
import Feit.SourceUnitarySeriesWordWeightsR8
import Feit.SourceUnitaryWholeWordRecognitionR8
import Feit.SourceUnitaryWordCompensationR8
import Feit.ClassicalDLOriginalSelectionR7
import Feit.ClassicalDLOriginalNormalizerActionR7
import Feit.SourceUnitaryMixedPairedLowerActionsR7
import Feit.SourceUnitaryDiagonalActionsR7
import Feit.ClassicalBlockLeftCompensationR7
import Feit.SourceUnitaryMixedPairedActionR7

/-! ONE beta for the original arbitrary upper-series character, with signed
induction, field, bare uniqueness and actual normalizer properties, admits
corrections for EVERY original compensated optional graph/field stabilizer word.
The scalar multiplicity and actual LEFT Levi compensation are derived.
No Green/rho, supplied hc, or separate factor fixedness is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryMixedSeriesCorrectionR8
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

open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
variable (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient in
theorem exists_beta_with_corrections (chi : Irr (standardSU F K hquad n))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃beta : Irr M,
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : standardSU F K hquad n)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (standardSU F K hquad n) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (∀(g : standardGU F K hquad n)(b : Bool)(k : ℕ)(tau : K≃+*K)
        (htau : ∀x,iterateFrobeniusEquiv L p k (iK x)=iK (tau x)),
        Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*SourceOptionalWordActionR8.unitary F K hquad n b tau) chi=chi →
        ∃c : fixedTorus (inverseFrobenius F L) 1,
        ∃hc : ∀x,weight L (inverseFrobenius F L) d n lam
          (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
            weight L (inverseFrobenius F L) d n lam x,
        ∃(u : standardSU F K hquad n)(l : rationalL F L d n lam hn hLang K hquad iK W),
          g*(SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad iK)⁻¹=(toGU F K hquad n) u*l.val ∧
          Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val*(SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK)) chi=chi ∧
          Irr.automorphism ((SourceUnitaryDiagonalActionsR7.lowerAction F L d n lam hn hLang K hquad iK W hW p l)*(SourceUnitaryMixedPairedLowerActionsR7.lowerAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK)) beta=beta) := by
  obtain ⟨beta,hbeta⟩ := SourceUnitaryMixedCompensatedSelectionR8.exists_beta
    F L p d n lam hn hLang K hquad iK z hgraph psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift chi hchi
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2.1,hbeta.2.2.2.2.1,?_⟩
  intro g b k tau htau hfix
  obtain ⟨c,hc⟩ := SourceUnitarySeriesWordWeightsR8.mixed_weights
    F L p d n lam hn hLang K hquad iK psi U hEquivariance hPartition hAmbient z hgraph b k tau htau g chi hchi hfix
  have hfixed := SourceUnitaryWholeWordRecognitionR8.mixed_fixed F L p d n lam hn b k c hc hLang K hquad iK tau htau z hgraph g chi hfix
  obtain ⟨u,l,hu,hl⟩ := SourceUnitaryWordCompensationR8.exists_left_correction
    F L d n lam hn hLang K hquad iK W hW (g*(SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad iK)⁻¹) (SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad iK) chi hfixed
  exact ⟨c,hc,u,l,hu,hl,(hbeta.2.2.2.2.2 l b k c hc).mp hl⟩

end Feit.SourceUnitaryMixedSeriesCorrectionR8
