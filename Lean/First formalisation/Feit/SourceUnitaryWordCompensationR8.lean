import Feit.SourceUnitaryRationalSupplementR7
import Feit.RegularGroupConjugationR7
import Feit.RegularCharacterCompensationR8

/-! Actual SAME-h original G=N*L gives a LEFT Levi compensation for any
whole automorphism fixing chi after a regular-group correction. No claim
that the original correction itself lies in L, and no separate fixedness. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWordCompensationR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceUnitaryConcretePrimalR7
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7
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

include hw in
theorem exists_left_correction (g : standardGU F K hquad n) (A : MulAut (standardSU F K hquad n)) (chi : Irr (standardSU F K hquad n))
    (hfix : Irr.automorphism ((RegularGroupConjugationR7.Unitary.action F K hquad n) g*A) chi=chi) :
    ∃(u : standardSU F K hquad n)(l : rationalL F L d n lam hn hLang K hquad iK w),g=(toGU F K hquad n) u*l.val ∧
      Irr.automorphism ((RegularGroupConjugationR7.Unitary.action F K hquad n) l.val*A) chi=chi := by
  exact RegularCharacterCompensationR8.exists_left_correction
    (standardSU F K hquad n) (standardGU F K hquad n) (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n) (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
    (rationalL F L d n lam hn hLang K hquad iK w)
    (fun x => by
      obtain ⟨u,l,h⟩ := SourceUnitaryRationalSupplementR7.exists_special_factor F L d n lam hn hLang K hquad iK w hw x
      exact ⟨u,l,h.symm⟩)
    g A chi hfix

end Feit.SourceUnitaryWordCompensationR8
