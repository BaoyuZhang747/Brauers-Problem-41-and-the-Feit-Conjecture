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
namespace Feit.SourceLinearCompensatedSeriesR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceLinearConcretePrimalR7
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open FiniteFieldFixedMatricesR3 VirtualFiberProduct 

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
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

include hp hchar hEquivariance in
theorem raw_mem (s : rationalDual F L D false) (hs : semisimple F L D s.val)
    (g : GeneralLinearGroup (Fin n) F) (A : MulAut (SpecialLinearGroup (Fin n) F))
    (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : pullbackIrr eN chi∈series p psi U D false s)
    (hfix : Irr.automorphism (RegularGroupConjugationR7.Linear.action F n g*A) chi=chi) :
    pullbackIrr eN (Irr.automorphism A chi)∈series p psi U D false s := by
  apply (SourceLinearRegularSeriesR7.upper_series F L d n lam hn hLang w hw p psi U hEquivariance s hs g (Irr.automorphism A chi)).mpr
  rw [←Irr.automorphism_mul,hfix]
  exact hchi

end Feit.SourceLinearCompensatedSeriesR8
