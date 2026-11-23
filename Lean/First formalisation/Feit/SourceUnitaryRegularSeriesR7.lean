import Feit.SourceUnitaryDiagonalActionsR7
import Feit.RegularGroupConjugationR7
import Feit.RegularCharacterSeriesSupplementR7

/-! The actual regular GL/GU group preserves the upper rational series.
The source G=N*L cover and diagonal-series stability are proved upstream;
neither is assumed here. Same original h, subgroup, parameter and U. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRegularSeriesR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceUnitaryConcretePrimalR7
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open FiniteFieldFixedMatricesR3 VirtualFiberProduct CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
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

include hp hchar hEquivariance in
theorem upper_series (s : rationalDual F L D false) (hs : semisimple F L D s.val)
    (g : standardGU F K hquad n) (chi : Irr (standardSU F K hquad n)) :
    pullbackIrr eN chi∈series p psi U D false s ↔
      pullbackIrr eN (Irr.automorphism (RegularGroupConjugationR7.Unitary.action F K hquad n g) chi)∈series p psi U D false s := by
  exact RegularCharacterSeriesSupplementR7.series_preserved
    (standardSU F K hquad n) (standardGU F K hquad n) (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n) (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
    (rationalL F L d n lam hn hLang K hquad iK w)
    (fun g => by
      obtain ⟨u,l,h⟩ := SourceUnitaryRationalSupplementR7.exists_special_factor F L d n lam hn hLang K hquad iK w hw g
      exact ⟨u,l,h.symm⟩)
    {theta | pullbackIrr eN theta∈series p psi U D false s}
    (fun l theta => SourceUnitaryDiagonalActionsR7.upper_series F L d n lam hn hLang K hquad iK w hw p l psi U hEquivariance s hs theta)
    g chi

end Feit.SourceUnitaryRegularSeriesR7
