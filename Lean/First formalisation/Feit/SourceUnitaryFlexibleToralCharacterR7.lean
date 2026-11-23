import Feit.ClassicalDiagonalToralEvaluationR7
import Feit.SourceUnitaryFlexibleDualR7
import Feit.SourceFixedDiagonalExponentR7

/-! SAME-psi intrinsic toral evaluation for the original source parameter
through any proved block reversal. No involutivity is used. The reversal,
block preservation and source centralizer containment are actual explicit
construction obligations, not published assumptions. No toral-column or
Green-series comparison is inferred. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.SourceUnitaryFlexibleToralCharacterR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 GeneralLinearWeightCentralizerR6
open SourceUnitaryConcreteDualR7 ClassicalBlockRationalDLInterfaceR7
open ClassicalBlockDiagonalTorusR7 ClassicalToralDualityEvaluationInterfaceR7
open SourcePermutationCyclePairingR7 BoundedPermutationOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "e" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
local notation "Q" => (-(Nat.card F : ℤ))
local notation "s₀" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam
local instance orbitFintype : Fintype (Orbits e) := Fintype.ofFinite _

def scalarTuple (r : Equiv.Perm (Fin n)) : Fin n → fixedTorus (inverseFrobenius F L) d := fun i =>
  ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm (r.symm i)).1

theorem scalarTuple_value (r : Equiv.Perm (Fin n)) (i : Fin n) :
    (scalarTuple F L d n lam r i).val =
      (eigenvalue L (inverseFrobenius F L) d n lam ∘
        (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm ∘ r.symm) i := rfl

theorem scalarTuple_fixed (r : Equiv.Perm (Fin n)) (hr : r*e*r⁻¹=e⁻¹) (i : Fin n) :
    (scalarTuple F L d n lam r (e i)).val ^ Q = (scalarTuple F L d n lam r i).val := by
  have hf := SourceUnitaryFlexibleDualR7.dual_fixed F L d n lam r hr
  rw [SourceUnitaryFlexibleDualR7.dual_diagonal] at hf
  exact SourceFixedDiagonalExponentR7.unitary_fixed_power F L n e _ hf i

variable (hn : 0 < n)

theorem lowerParameter_mem (w : Index L (inverseFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j,
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i) =
        w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i = w j)
    (r : Equiv.Perm (Fin n))
    (hr : r * SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam * r⁻¹ =
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹)
    (hblock : ∀ i j,
      SourceUnitaryInverseDualParameterR7.weights F L d n lam w (r i) =
        SourceUnitaryInverseDualParameterR7.weights F L d n lam w (r j) ↔
      SourceUnitaryInverseDualParameterR7.weights F L d n lam w i =
        SourceUnitaryInverseDualParameterR7.weights F L d n lam w j)
    (hc : FullProjectiveCentralizerR6.fullCentralizer L
      (Index L (inverseFrobenius F L) d n lam)
      (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam) ≤
        centralizer (Index L (inverseFrobenius F L) d n lam) w L) :
    SourceUnitaryFlexibleDualR7.lowerParameter F L d n lam hn w hw r hr hblock hc ∈
      dualTorusPoints F L (datum F L d n lam hn w hw) true
        (diagonalPair F L (datum F L d n lam hn w hw) true) := by
  apply diagonal_mem_dual F L _ true _
    (fun i => (scalarTuple F L d n lam r i).val)
  change ProjGenLinGroup.mk (SourceUnitaryFlexibleDualR7.dualMatrix F L d n lam r) = _
  rw [SourceUnitaryFlexibleDualR7.dual_diagonal]
  rfl

def lowerTorusParameter (w : Index L (inverseFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j,
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i) =
        w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i = w j)
    (r : Equiv.Perm (Fin n))
    (hr : r * SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam * r⁻¹ =
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹)
    (hblock : ∀ i j,
      SourceUnitaryInverseDualParameterR7.weights F L d n lam w (r i) =
        SourceUnitaryInverseDualParameterR7.weights F L d n lam w (r j) ↔
      SourceUnitaryInverseDualParameterR7.weights F L d n lam w i =
        SourceUnitaryInverseDualParameterR7.weights F L d n lam w j)
    (hc : FullProjectiveCentralizerR6.fullCentralizer L
      (Index L (inverseFrobenius F L) d n lam)
      (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam) ≤
        centralizer (Index L (inverseFrobenius F L) d n lam) w L) :
    dualTorusPoints F L (datum F L d n lam hn w hw) true
      (diagonalPair F L (datum F L d n lam hn w hw) true) :=
  ⟨SourceUnitaryFlexibleDualR7.lowerParameter F L d n lam hn w hw r hr hblock hc,
    lowerParameter_mem F L d n lam hn w hw r hr hblock hc⟩

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

def cycleProduct (r : Equiv.Perm (Fin n))
    (hr : r*e*r⁻¹=e⁻¹) (u : Fin n → Lˣ) (hu : ∀ i, u (e i) = u i ^ Q) : ℂˣ :=
  ∏ o : Orbits e, SourceScalarTorusPairingR4.pairing L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ)
    (inverseFrobenius F L) Q (ActualSourceScalarLabelsR5.unitary_power F L)
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L)
    (Function.minimalPeriod e o.out)
    (FinitePermutationCycleProductR7.minimalPeriod_pos (Fin n) e o)
    (dualPoint (Fin n) e Q L (inverseFrobenius F L) (ActualSourceScalarLabelsR5.unitary_power F L)
      (fun i => (scalarTuple F L d n lam r i).val)
      (scalarTuple_fixed F L d n lam r hr)
      (Function.minimalPeriod e o.out) o.out Function.iterate_minimalPeriod)
    (primalPoint (Fin n) e Q L (inverseFrobenius F L) (ActualSourceScalarLabelsR5.unitary_power F L)
      u hu (Function.minimalPeriod e o.out) o.out Function.iterate_minimalPeriod)

variable (U : PublishedSource F L p ψ)
  (hEval : ToralDualityEvaluationInput F L p ψ U)

include hEval in
theorem lower_cycle_evaluation (hd : 0 < d) (w : Index L (inverseFrobenius F L) d n lam → ℤ)
    (hw : ∀ i j,
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i) =
        w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i = w j)
    (r : Equiv.Perm (Fin n))
    (hr : r * SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam * r⁻¹ =
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹)
    (hblock : ∀ i j,
      SourceUnitaryInverseDualParameterR7.weights F L d n lam w (r i) =
        SourceUnitaryInverseDualParameterR7.weights F L d n lam w (r j) ↔
      SourceUnitaryInverseDualParameterR7.weights F L d n lam w i =
        SourceUnitaryInverseDualParameterR7.weights F L d n lam w j)
    (hc : FullProjectiveCentralizerR6.fullCentralizer L
      (Index L (inverseFrobenius F L) d n lam)
      (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam) ≤
        centralizer (Index L (inverseFrobenius F L) d n lam) w L)
    (t : torusPoints F L (datum F L d n lam hn w hw) true
      (diagonalPair F L (datum F L d n lam hn w hw) true)) :
    ∃ u : Fin n → Lˣ,
      t.val.val = ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) u ∧
      (∏ i, u i) = 1 ∧ ∃ hu : ∀ i, u (e i) = u i ^ Q,
      U.dualCharacter (datum F L d n lam hn w hw) true
        (diagonalPair F L (datum F L d n lam hn w hw) true)
        (lowerTorusParameter F L d n lam hn w hw r hr hblock hc) t =
          cycleProduct F L d n lam p ψ r hr u hu := by
  let h := (Q ^ d - 1).natAbs
  have hh : 0 < h := SourceScalarTorusConventionR4.order_pos L Q
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L) d hd
  have hp : h.Coprime p := SourceScalarTorusConventionR4.order_coprime L p Q
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L) d hd
  let s : Fin n → rootsOfUnity h L := fun i =>
    ScalarTorusCardinalityR3.rootsEquiv L (inverseFrobenius F L) Q
      (ActualSourceScalarLabelsR5.unitary_power F L) d (scalarTuple F L d n lam r i)
  have hsfix : ∀ i, (s (e i)).val ^ Q = (s i).val := scalarTuple_fixed F L d n lam r hr
  have hsdiag : (lowerTorusParameter F L d n lam hn w hw r hr hblock hc).val.val =
      ProjGenLinGroup.mk (ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
        (fun i => (s i).val)) := by
    change ProjGenLinGroup.mk (SourceUnitaryFlexibleDualR7.dualMatrix F L d n lam r) = _
    rw [SourceUnitaryFlexibleDualR7.dual_diagonal]
    rfl
  obtain ⟨u, htu, hprod, hu, hv⟩ :=
    ClassicalDiagonalToralEvaluationR7.exists_cycle_evaluation F L p ψ U hEval
      (datum F L d n lam hn w hw) true (inverseFrobenius F L)
      (ActualSourceScalarLabelsR5.unitary_power F L) (ActualSourceScalarLabelsR5.unitary_cast_zero F L)
      h hh hp s hsfix (lowerTorusParameter F L d n lam hn w hw r hr hblock hc) hsdiag t
  exact ⟨u, htu, hprod, hu, hv⟩

end Feit.SourceUnitaryFlexibleToralCharacterR7
