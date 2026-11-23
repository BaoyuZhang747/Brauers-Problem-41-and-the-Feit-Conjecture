import Feit.ClassicalDiagonalToralEvaluationR7
import Feit.SourceUnitaryDiagonalDualTorusR7
import Feit.SourceUnitaryDualExponentCoordinatesR7

/-! The registered intrinsic toral character at the SAME original Unitary
dual parameter is the product of its actual minimal-cycle scalar pairings.
The original index map and constructed reversal remain literal. Both source
weight choices discharge full-centralizer containment. No DL-column/Green
comparison or rational-series membership is supplied or inferred. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.SourceUnitaryIntrinsicToralCharacterR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open GeneralLinearWeightCentralizerR6 SourceUnitaryConcreteDualR7
open SourceUnitaryDualExponentCoordinatesR7 ClassicalBlockRationalDLInterfaceR7
open ClassicalBlockDiagonalTorusR7 ClassicalToralDualityEvaluationInterfaceR7
open SourcePermutationCyclePairingR7 BoundedPermutationOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0 < n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "e" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
local notation "Q" => (-(Nat.card F : ℤ))
local notation "s₀" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam
local instance orbitFintype : Fintype (Orbits e) := Fintype.ofFinite _

def lowerTorusParameter (w : S → ℤ) (hw : ∀ i j, w (E i) = w (E j) ↔ w i = w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀ ≤ centralizer S w L) :
    dualTorusPoints F L (datum F L d n lam hn w hw) true
      (diagonalPair F L (datum F L d n lam hn w hw) true) :=
  ⟨lowerParameter F L d n lam hn w hw hs,
    SourceUnitaryDiagonalDualTorusR7.lowerParameter_mem F L d n lam hn w hw hs⟩

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

def cycleProduct (w : S → ℤ) (hw : ∀ i j, w (E i) = w (E j) ↔ w i = w j)
    (u : Fin n → Lˣ) (hu : ∀ i, u (e i) = u i ^ Q) : ℂˣ :=
  ∏ o : Orbits e, SourceScalarTorusPairingR4.pairing L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ)
    (inverseFrobenius F L) Q (ActualSourceScalarLabelsR5.unitary_power F L)
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L)
    (Function.minimalPeriod e o.out)
    (FinitePermutationCycleProductR7.minimalPeriod_pos (Fin n) e o)
    (dualPoint (Fin n) e Q L (inverseFrobenius F L) (ActualSourceScalarLabelsR5.unitary_power F L)
      (fun i => (scalarTuple F L d n lam w hw i).val)
      (scalarTuple_fixed F L d n lam w hw)
      (Function.minimalPeriod e o.out) o.out Function.iterate_minimalPeriod)
    (primalPoint (Fin n) e Q L (inverseFrobenius F L) (ActualSourceScalarLabelsR5.unitary_power F L)
      u hu (Function.minimalPeriod e o.out) o.out Function.iterate_minimalPeriod)

variable (U : PublishedSource F L p ψ)
  (hEval : ToralDualityEvaluationInput F L p ψ U)

include hEval in
theorem lower_cycle_evaluation (hd : 0 < d)
    (w : S → ℤ) (hw : ∀ i j, w (E i) = w (E j) ↔ w i = w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀ ≤ centralizer S w L)
    (t : torusPoints F L (datum F L d n lam hn w hw) true
      (diagonalPair F L (datum F L d n lam hn w hw) true)) :
    ∃ u : Fin n → Lˣ,
      t.val.val = ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) u ∧
      (∏ i, u i) = 1 ∧ ∃ hu : ∀ i, u (e i) = u i ^ Q,
      U.dualCharacter (datum F L d n lam hn w hw) true
        (diagonalPair F L (datum F L d n lam hn w hw) true)
        (lowerTorusParameter F L d n lam hn w hw hs) t =
          cycleProduct F L d n lam p ψ w hw u hu := by
  let h := (Q ^ d - 1).natAbs
  have hh : 0 < h := SourceScalarTorusConventionR4.order_pos L Q
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L) d hd
  have hp : h.Coprime p := SourceScalarTorusConventionR4.order_coprime L p Q
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L) d hd
  let s : Fin n → rootsOfUnity h L := fun i =>
    ScalarTorusCardinalityR3.rootsEquiv L (inverseFrobenius F L) Q
      (ActualSourceScalarLabelsR5.unitary_power F L) d (scalarTuple F L d n lam w hw i)
  have hsfix : ∀ i, (s (e i)).val ^ Q = (s i).val := scalarTuple_fixed F L d n lam w hw
  have hsdiag : (lowerTorusParameter F L d n lam hn w hw hs).val.val =
      ProjGenLinGroup.mk (ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
        (fun i => (s i).val)) := by
    change ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.dualMatrix F L d n lam w hw) = _
    rw [SourceUnitaryInverseDualParameterR7.dual_diagonal]
    rfl
  obtain ⟨u, htu, hprod, hu, hc⟩ :=
    ClassicalDiagonalToralEvaluationR7.exists_cycle_evaluation F L p ψ U hEval
      (datum F L d n lam hn w hw) true (inverseFrobenius F L)
      (ActualSourceScalarLabelsR5.unitary_power F L) (ActualSourceScalarLabelsR5.unitary_cast_zero F L)
      h hh hp s hsfix (lowerTorusParameter F L d n lam hn w hw hs) hsdiag t
  exact ⟨u, htu, hprod, hu, hc⟩

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "h₀" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam

include hEval in
theorem orbit_cycle_evaluation (hd : 0 < d)
    (t : torusPoints F L (datum F L d n lam hn W₀ h₀) true
      (diagonalPair F L (datum F L d n lam hn W₀ h₀) true)) :
    ∃ u : Fin n → Lˣ,
      t.val.val = ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) u ∧
      (∏ i, u i) = 1 ∧ ∃ hu : ∀ i, u (e i) = u i ^ Q,
      U.dualCharacter (datum F L d n lam hn W₀ h₀) true
        (diagonalPair F L (datum F L d n lam hn W₀ h₀) true)
        ⟨orbitParameter F L d n lam hn, SourceUnitaryDiagonalDualTorusR7.orbitParameter_mem F L d n lam hn⟩ t =
          cycleProduct F L d n lam p ψ W₀ h₀ u hu :=
  lower_cycle_evaluation F L d n lam hn p ψ U hEval hd W₀ h₀
    (ScalarLabelOrbitWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam) t

variable (z : Lˣ)
  (hgraph : ∀ x, weight L (inverseFrobenius F L) d n lam (z*x⁻¹) = weight L (inverseFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z hgraph
local notation "h₁" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z hgraph

include hEval in
theorem graph_cycle_evaluation (hd : 0 < d)
    (t : torusPoints F L (datum F L d n lam hn W₁ h₁) true
      (diagonalPair F L (datum F L d n lam hn W₁ h₁) true)) :
    ∃ u : Fin n → Lˣ,
      t.val.val = ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) u ∧
      (∏ i, u i) = 1 ∧ ∃ hu : ∀ i, u (e i) = u i ^ Q,
      U.dualCharacter (datum F L d n lam hn W₁ h₁) true
        (diagonalPair F L (datum F L d n lam hn W₁ h₁) true)
        ⟨graphParameter F L d n lam hn z hgraph,
          SourceUnitaryDiagonalDualTorusR7.graphParameter_mem F L d n lam hn z hgraph⟩ t =
          cycleProduct F L d n lam p ψ W₁ h₁ u hu :=
  lower_cycle_evaluation F L d n lam hn p ψ U hEval hd W₁ h₁
    (ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam z hgraph) t

end Feit.SourceUnitaryIntrinsicToralCharacterR7
