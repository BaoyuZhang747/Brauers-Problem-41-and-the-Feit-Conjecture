import Feit.SourceLinearDiagonalActionsR7
import Feit.RegularGroupConjugationR7
import Feit.RegularCharacterSeriesSupplementR7

/-! The actual regular GL/GU group preserves the upper rational series.
The source G=N*L cover and diagonal-series stability are proved upstream;
neither is assumed here. Same original h, subgroup, parameter and U. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRegularSeriesR7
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
theorem upper_series (s : rationalDual F L D false) (hs : semisimple F L D s.val)
    (g : GeneralLinearGroup (Fin n) F) (chi : Irr (SpecialLinearGroup (Fin n) F)) :
    pullbackIrr eN chi∈series p psi U D false s ↔
      pullbackIrr eN (Irr.automorphism (RegularGroupConjugationR7.Linear.action F n g) chi)∈series p psi U D false s := by
  exact RegularCharacterSeriesSupplementR7.series_preserved
    (SpecialLinearGroup (Fin n) F) (GeneralLinearGroup (Fin n) F) (SpecialLinearGroup.toGL)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n) (RegularGroupConjugationR7.Linear.action F n)
    (RegularGroupConjugationR7.Linear.action_square F n)
    (rationalL F L d n lam hn hLang w)
    (fun g => by
      obtain ⟨u,l,h⟩ := SourceLinearRationalSupplementR7.exists_special_factor F L d n lam hn hLang w hw g
      exact ⟨u,l,h.symm⟩)
    {theta | pullbackIrr eN theta∈series p psi U D false s}
    (fun l theta => SourceLinearDiagonalActionsR7.upper_series F L d n lam hn hLang w hw p l psi U hEquivariance s hs theta)
    g chi

end Feit.SourceLinearRegularSeriesR7
