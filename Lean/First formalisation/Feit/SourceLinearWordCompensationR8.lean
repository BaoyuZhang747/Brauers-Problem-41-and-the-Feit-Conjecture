import Feit.SourceLinearRationalSupplementR7
import Feit.RegularGroupConjugationR7
import Feit.RegularCharacterCompensationR8

/-! Actual SAME-h original G=N*L gives a LEFT Levi compensation for any
whole automorphism fixing chi after a regular-group correction. No claim
that the original correction itself lies in L, and no separate fixedness. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearWordCompensationR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceLinearConcretePrimalR7
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7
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

include hw in
theorem exists_left_correction (g : GeneralLinearGroup (Fin n) F) (A : MulAut (SpecialLinearGroup (Fin n) F)) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hfix : Irr.automorphism ((RegularGroupConjugationR7.Linear.action F n) g*A) chi=chi) :
    ∃(u : SpecialLinearGroup (Fin n) F)(l : rationalL F L d n lam hn hLang w),g=(SpecialLinearGroup.toGL) u*l.val ∧
      Irr.automorphism ((RegularGroupConjugationR7.Linear.action F n) l.val*A) chi=chi := by
  exact RegularCharacterCompensationR8.exists_left_correction
    (SpecialLinearGroup (Fin n) F) (GeneralLinearGroup (Fin n) F) (SpecialLinearGroup.toGL)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n) (RegularGroupConjugationR7.Linear.action F n)
    (RegularGroupConjugationR7.Linear.action_square F n)
    (rationalL F L d n lam hn hLang w)
    (fun x => by
      obtain ⟨u,l,h⟩ := SourceLinearRationalSupplementR7.exists_special_factor F L d n lam hn hLang w hw x
      exact ⟨u,l,h.symm⟩)
    g A chi hfix

end Feit.SourceLinearWordCompensationR8
