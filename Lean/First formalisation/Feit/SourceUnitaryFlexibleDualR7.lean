import Feit.SourceUnitaryConcreteDualR7

/-! Actual original parameter transport through ANY proved block reversal.
No involutivity is required. The finite simultaneous-block construction can
supply r and its two proved properties without changing the original datum.
These properties are explicit construction obligations, not OLD inputs. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryFlexibleDualR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open GeneralLinearWeightCentralizerR6 WeightCentralizerSemilinearR6
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3
open SourceUnitaryFixedReindexR6 SourceUnitaryFrobeniusCentralizerR6
open SourceUnitaryInverseDualParameterR7 BlockReversalMatrixTransportR7
open ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "e" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
local notation "a" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "s₀" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam

def dualMatrix (r : Equiv.Perm (Fin n)) : GeneralLinearGroup (Fin n) L :=
  reindex (Fin n) L r (primalMatrix F L d n lam)

def parameter (r : Equiv.Perm (Fin n)) : ProjGenLinGroup (Fin n) L :=
  ProjGenLinGroup.mk (dualMatrix F L d n lam r)

theorem dual_fixed (r : Equiv.Perm (Fin n)) (hr : r*e*r⁻¹=e⁻¹) :
    ambient (Fin n) L (e).symm true (qFrobeniusEquiv F L) (dualMatrix F L d n lam r)=
      dualMatrix F L d n lam r :=
  (fixed_iff (Fin n) L e r hr true (qFrobeniusEquiv F L)
    (primalMatrix F L d n lam)).mpr (primal_fixed F L d n lam)

theorem parameter_fixed (r : Equiv.Perm (Fin n)) (hr : r*e*r⁻¹=e⁻¹) :
    ProjectiveMatrixFrobeniusR7.action (Fin n) L (e).symm true (qFrobeniusEquiv F L)
      (parameter F L d n lam r)=parameter F L d n lam r := by
  rw [parameter,ProjectiveMatrixFrobeniusR7.action_mk,dual_fixed F L d n lam r hr]

theorem dual_diagonal (r : Equiv.Perm (Fin n)) :
    dualMatrix F L d n lam r=ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
      (eigenvalue L (inverseFrobenius F L) d n lam ∘ (a).symm ∘ r.symm) := by
  rw [dualMatrix,primal_diagonal]
  exact SourceParameterReindexR7.diagonal (Fin n) (Fin n) L r
    (eigenvalue L (inverseFrobenius F L) d n lam ∘ (a).symm)

theorem parameter_full_contained (w : S → ℤ) (r : Equiv.Perm (Fin n))
    (hblock : ∀i j,weights F L d n lam w (r i)=weights F L d n lam w (r j) ↔
      weights F L d n lam w i=weights F L d n lam w j)
    (hc : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L)
    (x : ProjGenLinGroup (Fin n) L) (hx : Commute x (parameter F L d n lam r)) :
    x∈(centralizer (Fin n) (weights F L d n lam w) L).map ProjGenLinGroup.mk := by
  have h0 := SourceParameterReindexR7.projective_full_contained S (Fin n) L a w s₀ hc
  have h1 := (BlockReversalProjectiveTransportR7.full_centralizer_contained_iff
    (Fin n) L (weights F L d n lam w) r hblock
    (ProjGenLinGroup.mk (primalMatrix F L d n lam))).mpr h0
  apply h1 x
  simpa only [BlockReversalProjectiveTransportR7.projective_mk,parameter,dualMatrix] using hx

variable (hn : 0<n) (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (frobeniusIndex F L d n lam i)=w (frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn w hw

def lowerParameter
  (r : Equiv.Perm (Fin n)) (hr : r*(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)*r⁻¹=(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹)
  (hblock : ∀i j,weights F L d n lam w (r i)=weights F L d n lam w (r j) ↔
      weights F L d n lam w i=weights F L d n lam w j)
  (hc : FullProjectiveCentralizerR6.fullCentralizer L
    (Index L (inverseFrobenius F L) d n lam)
    (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)≤
      centralizer (Index L (inverseFrobenius F L) d n lam) w L) : rationalDual F L D true :=
  ⟨parameter F L d n lam r,parameter_fixed F L d n lam r hr,
    parameter_full_contained F L d n lam w r hblock hc _ (Commute.refl _)⟩

theorem lower_semisimple
  (r : Equiv.Perm (Fin n)) (hr : r*(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)*r⁻¹=(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹)
  (hblock : ∀i j,weights F L d n lam w (r i)=weights F L d n lam w (r j) ↔
      weights F L d n lam w i=weights F L d n lam w j)
  (hc : FullProjectiveCentralizerR6.fullCentralizer L
    (Index L (inverseFrobenius F L) d n lam)
    (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)≤
      centralizer (Index L (inverseFrobenius F L) d n lam) w L) : semisimple F L D
    (lowerParameter F L d n lam hn w hw r hr hblock hc).val := by
  refine ⟨1,eigenvalue L (inverseFrobenius F L) d n lam ∘ (a).symm ∘ r.symm,?_⟩
  change parameter F L d n lam r=_
  rw [parameter,dual_diagonal]
  simp only [one_mul,inv_one,mul_one]
  rfl

theorem lower_full_algebraic
  (r : Equiv.Perm (Fin n)) (hr : r*(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)*r⁻¹=(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹)
  (hblock : ∀i j,weights F L d n lam w (r i)=weights F L d n lam w (r j) ↔
      weights F L d n lam w i=weights F L d n lam w j)
  (hc : FullProjectiveCentralizerR6.fullCentralizer L
    (Index L (inverseFrobenius F L) d n lam)
    (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)≤
      centralizer (Index L (inverseFrobenius F L) d n lam) w L) : fullAlgebraicCentralizerContained F L D
    (lowerParameter F L d n lam hn w hw r hr hblock hc) := by
  intro x hx
  exact parameter_full_contained F L d n lam w r hblock hc x hx

theorem lower_full_rational
  (r : Equiv.Perm (Fin n)) (hr : r*(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)*r⁻¹=(SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹)
  (hblock : ∀i j,weights F L d n lam w (r i)=weights F L d n lam w (r j) ↔
      weights F L d n lam w i=weights F L d n lam w j)
  (hc : FullProjectiveCentralizerR6.fullCentralizer L
    (Index L (inverseFrobenius F L) d n lam)
    (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)≤
      centralizer (Index L (inverseFrobenius F L) d n lam) w L) : fullCentralizerContained F L D
    (lowerParameter F L d n lam hn w hw r hr hblock hc) := by
  intro x hx
  exact lower_full_algebraic F L d n lam hn w hw r hr hblock hc x.val hx

end Feit.SourceUnitaryFlexibleDualR7
