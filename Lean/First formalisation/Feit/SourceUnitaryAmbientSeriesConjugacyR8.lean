import Feit.SourceUnitaryCompensatedSeriesR8
import Feit.SourceUnitaryAmbientRawRecognitionR8
import Feit.ClassicalAmbientRawPairedR8
import Feit.ClassicalAmbientSeriesConjugacyR8
import Feit.OrdinaryIntersectionPacketCovarianceR6
import Feit.SourceUnitaryRegularSeriesR7
import Feit.SourceUnitaryDiagonalActionsR7
import Feit.RegularGroupConjugationR7
import Feit.RegularCharacterSeriesSupplementR7

/-! The actual regular GL/GU group preserves the upper rational series.
The source G=N*L cover and diagonal-series stability are proved upstream;
neither is assumed here. Same original h, subgroup, parameter and U. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryAmbientSeriesConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceUnitaryConcretePrimalR7
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open FiniteFieldFixedMatricesR3 VirtualFiberProduct CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn w hw
local notation "eN" => standardEquiv F L d n lam hn w hw hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L d n lam hn w hw hLang K hquad iK

variable (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)

variable (hPartition : RationalSeriesPartitionInput p psi U)
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)

include hclosed hp hchar hEquivariance hPartition hAmbient in
theorem parameter_conjugate (b : Bool) (k : ℕ) (tau : K≃+*K)
    (htau : ∀x,iterateFrobeniusEquiv L p k (iK x)=iK (tau x))
    (s : rationalDual F L D false) (hs : semisimple F L D s.val)
    (g : standardGU F K hquad n) (chi : Irr (standardSU F K hquad n))
    (hchi : pullbackIrr eN chi∈series p psi U D false s)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*SourceOptionalWordActionR8.unitary F K hquad n b tau) chi=chi) :
    ∃x : rationalDual F L D false,x*s*x⁻¹=
      (ClassicalAmbientRawActionR8.dualAction F L p D b
        (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k)).symm s := by
  let A := SourceUnitaryAmbientRawRecognitionR8.standardAction F L p d n lam hn b k hLang K hquad iK w hw
  let g0 := g*(SourceUnitaryAmbientRawRecognitionR8.inner F L p d n lam hn b k hLang K hquad iK)⁻¹
  have hf : Irr.automorphism (RegularGroupConjugationR7.Unitary.action F K hquad n g0*A) chi=chi := by
    change Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*(SourceUnitaryAmbientRawRecognitionR8.inner F L p d n lam hn b k hLang K hquad iK)⁻¹)*
      SourceUnitaryAmbientRawRecognitionR8.standardAction F L p d n lam hn b k hLang K hquad iK w hw) chi=chi
    rw [SourceUnitaryAmbientRawRecognitionR8.compensated F L p d n lam hn b k hLang K hquad iK tau htau w hw g]
    exact hfix
  have hm := SourceUnitaryCompensatedSeriesR8.raw_mem F L d n lam hn hLang K hquad iK w hw p psi U hEquivariance s hs g0 A chi hchi hf
  apply ClassicalAmbientSeriesConjugacyR8.inverse_parameter_conjugate F L p D
    (ClassicalAmbientRawPairedR8.paired F L p D b
      (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k))
    psi U hPartition hAmbient s hs (pullbackIrr eN chi) hchi
  change Irr.automorphism (ClassicalAmbientRawActionR8.primalAction F L p D b
    (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k))
      (pullbackIrr eN chi)∈series p psi U D false s
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eN _ A
    (SourceUnitaryAmbientRawRecognitionR8.standard_action F L p d n lam hn b k hLang K hquad iK w hw)]
  exact hm

end Feit.SourceUnitaryAmbientSeriesConjugacyR8
