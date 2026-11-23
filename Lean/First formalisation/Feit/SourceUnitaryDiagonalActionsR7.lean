import Feit.SourceUnitaryRationalSupplementR7
import Feit.ClassicalBlockDiagonalActionR7
import Feit.ClassicalDLOriginalSelectionR7
import Feit.StandardSpecialUnitaryAutomorphismsR3

/-! Actual original regular-Levi conjugation, transported through the SAME
Lang matrix and literal original subgroup. No diagonal-series stability
or action-square premise is supplied. Arbitrary invariant source weights. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryDiagonalActionsR7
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
variable (p : ℕ) (l : rationalL F L d n lam hn hLang K hquad iK w)

def pairedAction : PairedBlockAction F L p D :=
  ClassicalBlockDiagonalActionR7.pairedAction F L D (SourceUnitaryRationalSupplementR7.toBlock F L d n lam hn hLang K hquad iK w l)
    (SourceUnitaryRationalSupplementR7.toBlock_mem F L d n lam hn hLang K hquad iK w hw l) (SourceUnitaryRationalSupplementR7.toBlock_fixed F L d n lam hn hLang K hquad iK w hw l) p

theorem standard_action (x : rationalGroup F L D false) :
    eN ((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction false x)=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val (eN x) := by
  have h : unitEmbedding iK.toRingHom ((eN ((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction false x)).val)=
      unitEmbedding iK.toRingHom ((StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val (eN x)).val) := by
    rw [standard_embedding,StandardSpecialUnitaryAutomorphismsR3.conjugation_val,map_mul,map_mul,map_inv,
      SourceUnitaryRationalSupplementR7.toBlock_embedding,standard_embedding]
    change _*((SourceUnitaryRationalSupplementR7.toBlock F L d n lam hn hLang K hquad iK w l)*(show GeneralLinearGroup (Fin n) L from x.val)*(SourceUnitaryRationalSupplementR7.toBlock F L d n lam hn hLang K hquad iK w l)⁻¹)*_= _
    simp only [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  apply Subtype.ext
  exact unitEmbedding_injective iK.toRingHom h

def lowerAction : MulAut (rationalM F L d n lam hn hLang K hquad iK w) :=
  ((eM).symm.trans ((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction true)).trans eM

theorem lower_action (x : rationalGroup F L D true) :
    eM ((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction true x)=lowerAction F L d n lam hn hLang K hquad iK w hw p l (eM x) := by
  simp only [lowerAction,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem lowerAction_val (x : rationalM F L d n lam hn hLang K hquad iK w) :
    (lowerAction F L d n lam hn hLang K hquad iK w hw p l x).val=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val x.val := by
  obtain ⟨y,rfl⟩ := (eM).surjective x
  rw [←lower_action,lower_inclusion,lower_inclusion]
  have h : (⟨((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction true y).val,((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction true y).property.1⟩ :
      rationalGroup F L D false)=(pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction false ⟨y.val,y.property.1⟩ := rfl
  rw [h]
  exact standard_action F L d n lam hn hLang K hquad iK w hw p l _

variable [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)

include hp hchar hEquivariance in
theorem upper_series (s : rationalDual F L D false) (hs : semisimple F L D s.val)
    (chi : Irr (standardSU F K hquad n)) :
    pullbackIrr eN chi∈series p psi U D false s ↔
      pullbackIrr eN (Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l.val) chi)∈series p psi U D false s := by
  have h := ClassicalBlockDiagonalActionR7.series_preserved F L D (SourceUnitaryRationalSupplementR7.toBlock F L d n lam hn hLang K hquad iK w l)
    (SourceUnitaryRationalSupplementR7.toBlock_mem F L d n lam hn hLang K hquad iK w hw l) (SourceUnitaryRationalSupplementR7.toBlock_fixed F L d n lam hn hLang K hquad iK w hw l)
    p psi U hEquivariance false s hs (pullbackIrr eN chi)
  change _ ↔Irr.automorphism ((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction false) (pullbackIrr eN chi)∈_ at h
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eN _ _
    (standard_action F L d n lam hn hLang K hquad iK w hw p l) chi] at h
  exact h

include hp hchar hEquivariance in
theorem lower_series (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (beta : Irr (rationalM F L d n lam hn hLang K hquad iK w)) :
    pullbackIrr eM beta∈series p psi U D true s ↔
      pullbackIrr eM (Irr.automorphism (lowerAction F L d n lam hn hLang K hquad iK w hw p l) beta)∈series p psi U D true s := by
  have h := ClassicalBlockDiagonalActionR7.series_preserved F L D (SourceUnitaryRationalSupplementR7.toBlock F L d n lam hn hLang K hquad iK w l)
    (SourceUnitaryRationalSupplementR7.toBlock_mem F L d n lam hn hLang K hquad iK w hw l) (SourceUnitaryRationalSupplementR7.toBlock_fixed F L d n lam hn hLang K hquad iK w hw l)
    p psi U hEquivariance true s hs (pullbackIrr eM beta)
  change _ ↔Irr.automorphism ((pairedAction F L d n lam hn hLang K hquad iK w hw p l).primalAction true) (pullbackIrr eM beta)∈_ at h
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eM _ _
    (lower_action F L d n lam hn hLang K hquad iK w hw p l) beta] at h
  exact h

end Feit.SourceUnitaryDiagonalActionsR7
