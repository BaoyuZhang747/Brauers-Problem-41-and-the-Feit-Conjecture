import Feit.ConductorWidthGraph
import Mathlib.Data.Nat.Log

/-! The cut-code covering dimension is the ceiling base-two logarithm
of the actual graph chromatic number. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Graph
open Code

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
local instance graphChromaticEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

theorem cutCode_coveringDimension :
    coveringDimension (cutCode G) = Nat.clog 2 G.chromaticNumber.toNat := by
  apply le_antisymm
  · apply (wordsCover_iff_width_le (cutCode_fullSupport G) _).mp
    apply (wordsCover_iff_colorable G _).mpr
    exact (G.colorable_chromaticNumber_of_fintype).mono
      (Nat.le_pow_clog (by decide : 1 < 2) _)
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have h := (wordsCover_iff_width_le (cutCode_fullSupport G) _).mpr
      (le_rfl : coveringDimension (cutCode G) ≤ coveringDimension (cutCode G))
    have hc := (wordsCover_iff_colorable G _).mp h
    exact ENat.toNat_le_of_le_natCast hc.chromaticNumber_le

end Feit.ConductorWidth.Graph
