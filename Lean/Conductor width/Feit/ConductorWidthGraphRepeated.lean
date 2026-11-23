import Feit.ConductorWidthGraphChromatic
import Feit.ConductorWidthGraphDimension
import Feit.ConductorWidthCodeRepeat

/-! Parallel edges are repetitions of the underlying simple graph's
edge coordinates. Both manuscript cut-code invariants are unchanged. -/

noncomputable section
namespace Feit.ConductorWidth.Graph
open Code

variable {V E : Type*} [Fintype V] [Fintype E] (G : SimpleGraph V)
local instance graphRepeatedEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

theorem repeated_cutCode_coveringDimension (σ : E → G.edgeSet)
    (hσ : Function.Surjective σ) :
    coveringDimension (repeated (cutCode G) σ) = Nat.clog 2 G.chromaticNumber.toNat := by
  rw [repeated_coveringDimension (cutCode_fullSupport G) hσ, cutCode_coveringDimension]

theorem repeated_cutCode_finrank (hc : G.Connected) (σ : E → G.edgeSet)
    (hσ : Function.Surjective σ) :
    Module.finrank F₂ (repeated (cutCode G) σ) = Fintype.card V - 1 := by
  rw [repeated_finrank _ hσ, cutCode_finrank G hc]

theorem cutCode_finrank_pos (hc : G.Connected) (hV : 2 ≤ Fintype.card V) :
    0 < Module.finrank F₂ (cutCode G) := by
  rw [cutCode_finrank G hc]
  omega

end Feit.ConductorWidth.Graph
