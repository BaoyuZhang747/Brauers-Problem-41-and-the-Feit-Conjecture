import Feit.SourceUnitaryDLBareUniquenessR7
import Feit.ClassicalDLOriginalCoordinatesR7

/-! The SAME original beta has signed induction, value-field containment,
bare uniqueness and the actual algebraic-normalizer character criterion.
Normalization is expressed over every L-algebra in the SAME-h concrete
block coordinates; it is not finite-subgroup normalization. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryDLSelectedNormalizerR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 SourceUnitaryConcreteDualR7
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 VirtualFiberProduct
open ClassicalBlockDLEquivarianceInterfaceR7 ClassicalRationalSeriesConjugacyInterfaceR7
open CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (frobeniusIndex F L d n lam i)=w (frobeniusIndex F L d n lam j) ↔w i=w j)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (hcentral : FullProjectiveCentralizerR6.fullCentralizer L
      (Index L (inverseFrobenius F L) d n lam) (matrix L (inverseFrobenius F L) d n lam) ≤
    GeneralLinearWeightCentralizerR6.centralizer _ w L)
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)
local notation "D" => datum F L d n lam hn w hw
local notation "s" => lowerParameter F L d n lam hn w hw hcentral
local notation "eN" => standardEquiv F L d n lam hn w hw hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L d n lam hn w hw hLang K hquad iK

variable (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))

include hclosed hp hchar hSigned hGalois hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem exists_beta_with_normalizer (chi : Irr (standardSU F K hquad n))
    (hchi : pullbackIrr eN chi ∈ series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃ beta : Irr (rationalM F L d n lam hn hLang K hquad iK w),
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr (rationalM F L d n lam hn hLang K hquad iK w),
        pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →
        gamma=beta) ∧
      (∀g : standardSU F K hquad n,algebraicallyNormalizes (F:=F) (L:=L) D ((eN).symm g) →
        ∀a : MulAut (rationalM F L d n lam hn hLang K hquad iK w), (∀m,(a m).val=g*m.val*g⁻¹) →
          (Irr.automorphism a beta=beta ↔g∈rationalM F L d n lam hn hLang K hquad iK w)) := by
  obtain ⟨beta,hbeta⟩ := SourceUnitaryDLBareUniquenessR7.exists_beta_with_bare_uniqueness
    F L d n lam hn w hw hLang K hquad iK hcentral p psi U hSigned hGalois chi hchi
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2,?_⟩
  intro g hg a ha
  exact ClassicalDLOriginalCoordinatesR7.fixed_iff_mem F L D (standardSU F K hquad n)
    (rationalM F L d n lam hn hLang K hquad iK w) eN eM (lower_inclusion F L d n lam hn w hw hLang K hquad iK)
    p psi U hPartition hConjugacy hEquivariance hNormalizer hLift s
    (lower_semisimple F L d n lam hn w hw hcentral)
    (lower_full_rational F L d n lam hn w hw hcentral)
    (lower_full_algebraic F L d n lam hn w hw hcentral) beta hbeta.1 g hg a ha

end Feit.SourceUnitaryDLSelectedNormalizerR7
