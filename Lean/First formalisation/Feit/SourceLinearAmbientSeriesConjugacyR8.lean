import Feit.SourceLinearCompensatedSeriesR8
import Feit.SourceLinearAmbientRawRecognitionR8
import Feit.ClassicalAmbientRawPairedR8
import Feit.ClassicalAmbientSeriesConjugacyR8
import Feit.OrdinaryIntersectionPacketCovarianceR6
import Feit.SourceLinearRegularSeriesR7
import Feit.SourceLinearDiagonalActionsR7
import Feit.RegularGroupConjugationR7
import Feit.RegularCharacterSeriesSupplementR7

/-! The actual regular GL/GU group preserves the upper rational series.
The source G=N*L cover and diagonal-series stability are proved upstream;
neither is assumed here. Same original h, subgroup, parameter and U. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearAmbientSeriesConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceLinearConcretePrimalR7
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open FiniteFieldFixedMatricesR3 VirtualFiberProduct 

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn w hw
local notation "eN" => standardEquiv F L d n lam hn w hw hLang
local notation "eM" => lowerStandardEquiv F L d n lam hn w hw hLang

variable (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)

variable (hPartition : RationalSeriesPartitionInput p psi U)
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)

include hclosed hp hchar hEquivariance hPartition hAmbient in
theorem parameter_conjugate (b : Bool) (k : ℕ) (tau : F≃+*F)
    (htau : ∀x,iterateFrobeniusEquiv L p k (algebraMap F L x)=algebraMap F L (tau x))
    (s : rationalDual F L D false) (hs : semisimple F L D s.val)
    (g : GeneralLinearGroup (Fin n) F) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : pullbackIrr eN chi∈series p psi U D false s)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*SourceOptionalWordActionR8.linear F n b tau) chi=chi) :
    ∃x : rationalDual F L D false,x*s*x⁻¹=
      (ClassicalAmbientRawActionR8.dualAction F L p D b
        (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k)).symm s := by
  let A := SourceLinearAmbientRawRecognitionR8.standardAction F L p d n lam hn b k hLang w hw
  let g0 := g*(SourceLinearAmbientRawRecognitionR8.inner F L p d n lam hn b k hLang)⁻¹
  have hf : Irr.automorphism (RegularGroupConjugationR7.Linear.action F n g0*A) chi=chi := by
    change Irr.automorphism (LinearMatrixConjugationR3.specialLinear (g*(SourceLinearAmbientRawRecognitionR8.inner F L p d n lam hn b k hLang)⁻¹)*
      SourceLinearAmbientRawRecognitionR8.standardAction F L p d n lam hn b k hLang w hw) chi=chi
    rw [SourceLinearAmbientRawRecognitionR8.compensated F L p d n lam hn b k hLang tau htau w hw g]
    exact hfix
  have hm := SourceLinearCompensatedSeriesR8.raw_mem F L d n lam hn hLang w hw p psi U hEquivariance s hs g0 A chi hchi hf
  apply ClassicalAmbientSeriesConjugacyR8.inverse_parameter_conjugate F L p D
    (ClassicalAmbientRawPairedR8.paired F L p D b
      (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k))
    psi U hPartition hAmbient s hs (pullbackIrr eN chi) hchi
  change Irr.automorphism (ClassicalAmbientRawActionR8.primalAction F L p D b
    (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k))
      (pullbackIrr eN chi)∈series p psi U D false s
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eN _ A
    (SourceLinearAmbientRawRecognitionR8.standard_action F L p d n lam hn b k hLang w hw)]
  exact hm

end Feit.SourceLinearAmbientSeriesConjugacyR8
