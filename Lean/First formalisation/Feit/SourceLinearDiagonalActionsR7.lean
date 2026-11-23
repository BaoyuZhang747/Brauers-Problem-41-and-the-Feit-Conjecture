import Feit.SourceLinearRationalSupplementR7
import Feit.ClassicalBlockDiagonalActionR7
import Feit.ClassicalDLOriginalSelectionR7
import Feit.LinearMatrixConjugationR3

/-! Actual original regular-Levi conjugation, transported through the SAME
Lang matrix and literal original subgroup. No diagonal-series stability
or action-square premise is supplied. Arbitrary invariant source weights. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearDiagonalActionsR7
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
variable (p : ℕ) (l : rationalL F L d n lam hn hLang w)

def pairedAction : PairedBlockAction F L p D :=
  ClassicalBlockDiagonalActionR7.pairedAction F L D (SourceLinearRationalSupplementR7.toBlock F L d n lam hn hLang w l)
    (SourceLinearRationalSupplementR7.toBlock_mem F L d n lam hn hLang w hw l) (SourceLinearRationalSupplementR7.toBlock_fixed F L d n lam hn hLang w hw l) p

theorem standard_action (x : rationalGroup F L D false) :
    eN ((pairedAction F L d n lam hn hLang w hw p l).primalAction false x)=LinearMatrixConjugationR3.specialLinear l.val (eN x) := by
  have h : unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (eN ((pairedAction F L d n lam hn hLang w hw p l).primalAction false x)))=
      unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear l.val (eN x))) := by
    rw [standard_embedding,LinearMatrixConjugationR3.toGL_specialLinear,map_mul,map_mul,map_inv,
      SourceLinearRationalSupplementR7.toBlock_embedding,standard_embedding]
    change _*((SourceLinearRationalSupplementR7.toBlock F L d n lam hn hLang w l)*(show GeneralLinearGroup (Fin n) L from x.val)*(SourceLinearRationalSupplementR7.toBlock F L d n lam hn hLang w l)⁻¹)*_= _
    simp only [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  apply Subtype.ext
  exact congrArg Units.val (unitEmbedding_injective (algebraMap F L) h)

def lowerAction : MulAut (rationalM F L d n lam hn hLang w) :=
  ((eM).symm.trans ((pairedAction F L d n lam hn hLang w hw p l).primalAction true)).trans eM

theorem lower_action (x : rationalGroup F L D true) :
    eM ((pairedAction F L d n lam hn hLang w hw p l).primalAction true x)=lowerAction F L d n lam hn hLang w hw p l (eM x) := by
  simp only [lowerAction,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem lowerAction_val (x : rationalM F L d n lam hn hLang w) :
    (lowerAction F L d n lam hn hLang w hw p l x).val=LinearMatrixConjugationR3.specialLinear l.val x.val := by
  obtain ⟨y,rfl⟩ := (eM).surjective x
  rw [←lower_action,lower_inclusion,lower_inclusion]
  have h : (⟨((pairedAction F L d n lam hn hLang w hw p l).primalAction true y).val,((pairedAction F L d n lam hn hLang w hw p l).primalAction true y).property.1⟩ :
      rationalGroup F L D false)=(pairedAction F L d n lam hn hLang w hw p l).primalAction false ⟨y.val,y.property.1⟩ := rfl
  rw [h]
  exact standard_action F L d n lam hn hLang w hw p l _

variable [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)

include hp hchar hEquivariance in
theorem upper_series (s : rationalDual F L D false) (hs : semisimple F L D s.val)
    (chi : Irr (SpecialLinearGroup (Fin n) F)) :
    pullbackIrr eN chi∈series p psi U D false s ↔
      pullbackIrr eN (Irr.automorphism (LinearMatrixConjugationR3.specialLinear l.val) chi)∈series p psi U D false s := by
  have h := ClassicalBlockDiagonalActionR7.series_preserved F L D (SourceLinearRationalSupplementR7.toBlock F L d n lam hn hLang w l)
    (SourceLinearRationalSupplementR7.toBlock_mem F L d n lam hn hLang w hw l) (SourceLinearRationalSupplementR7.toBlock_fixed F L d n lam hn hLang w hw l)
    p psi U hEquivariance false s hs (pullbackIrr eN chi)
  change _ ↔Irr.automorphism ((pairedAction F L d n lam hn hLang w hw p l).primalAction false) (pullbackIrr eN chi)∈_ at h
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eN _ _
    (standard_action F L d n lam hn hLang w hw p l) chi] at h
  exact h

include hp hchar hEquivariance in
theorem lower_series (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (beta : Irr (rationalM F L d n lam hn hLang w)) :
    pullbackIrr eM beta∈series p psi U D true s ↔
      pullbackIrr eM (Irr.automorphism (lowerAction F L d n lam hn hLang w hw p l) beta)∈series p psi U D true s := by
  have h := ClassicalBlockDiagonalActionR7.series_preserved F L D (SourceLinearRationalSupplementR7.toBlock F L d n lam hn hLang w l)
    (SourceLinearRationalSupplementR7.toBlock_mem F L d n lam hn hLang w hw l) (SourceLinearRationalSupplementR7.toBlock_fixed F L d n lam hn hLang w hw l)
    p psi U hEquivariance true s hs (pullbackIrr eM beta)
  change _ ↔Irr.automorphism ((pairedAction F L d n lam hn hLang w hw p l).primalAction true) (pullbackIrr eM beta)∈_ at h
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eM _ _
    (lower_action F L d n lam hn hLang w hw p l) beta] at h
  exact h

end Feit.SourceLinearDiagonalActionsR7
