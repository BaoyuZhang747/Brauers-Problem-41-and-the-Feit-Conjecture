import Feit.ClassicalBlockDiagonalTorusR7
import Feit.SourceLinearConcreteDualR7

/-! The SAME original linear source parameter belongs to the literal
diagonal dual torus after the constructed inverse-permutation transport.
The actual eigenvalue reindexing and block reversal are retained. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearDiagonalDualTorusR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open GeneralLinearWeightCentralizerR6 SourceLinearConcreteDualR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDiagonalTorusR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "s₀" => ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam

theorem lowerParameter_mem (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L) :
    lowerParameter F L d n lam hn w hw hs∈dualTorusPoints F L
      (datum F L d n lam hn w hw) true (diagonalPair F L (datum F L d n lam hn w hw) true) := by
  apply diagonal_mem_dual F L _ true _
    (eigenvalue L (scalarFrobenius F L) d n lam ∘
      (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm ∘
      (SourceLinearInverseDualParameterR7.reversal F L d n lam w hw).symm)
  change ProjGenLinGroup.mk (SourceLinearInverseDualParameterR7.dualMatrix F L d n lam w hw)=_
  rw [SourceLinearInverseDualParameterR7.dual_diagonal]
  rfl

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "h₀" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam

theorem orbitParameter_mem :
    orbitParameter F L d n lam hn∈dualTorusPoints F L (datum F L d n lam hn W₀ h₀) true
      (diagonalPair F L (datum F L d n lam hn W₀ h₀) true) :=
  lowerParameter_mem F L d n lam hn W₀ h₀ _

variable (z : Lˣ)
  (hgraph : ∀ x,weight L (scalarFrobenius F L) d n lam (z*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z hgraph
local notation "h₁" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z hgraph

theorem graphParameter_mem :
    graphParameter F L d n lam hn z hgraph∈dualTorusPoints F L (datum F L d n lam hn W₁ h₁) true
      (diagonalPair F L (datum F L d n lam hn W₁ h₁) true) :=
  lowerParameter_mem F L d n lam hn W₁ h₁ _

end Feit.SourceLinearDiagonalDualTorusR7
