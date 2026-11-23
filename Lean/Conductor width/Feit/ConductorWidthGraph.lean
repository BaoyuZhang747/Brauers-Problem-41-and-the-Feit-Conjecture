import Feit.ConductorWidthGraphCut
import Feit.ConductorWidthGColor

/-! Covering the actual unordered edge set by j cuts is exactly proper
colorability by j-bit labels, hence colorability with 2^j colors. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Graph
open Code
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
local instance graphColoringEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

theorem wordsCover_iff_bit_coloring (j : ℕ) :
    WordsCover (cutCode G) j ↔ Nonempty (G.Coloring (Fin j → F₂)) := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    have hpre (i : Fin j) : ∃ f : V → F₂, difference G f = (w i : G.edgeSet → F₂) :=
      (w i).property
    choose f hf using hpre
    refine ⟨SimpleGraph.Coloring.mk (fun v i => f i v) ?_⟩
    intro u v huv heq
    obtain ⟨i, hi⟩ := hw ⟨s(u, v), huv⟩
    rw [← hf i] at hi
    exact hi (CharTwo.add_eq_zero.mpr (congrFun heq i))
  · rintro ⟨C⟩
    let w : Fin j → cutCode G := fun i =>
      ⟨difference G (fun v => C v i), ⟨fun v => C v i, rfl⟩⟩
    refine ⟨w, ?_⟩
    rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e ?_
    intro u v huv
    by_contra! hz
    apply C.valid huv
    funext i
    exact CharTwo.add_eq_zero.mp (hz i)

theorem wordsCover_iff_colorable (j : ℕ) :
    WordsCover (cutCode G) j ↔ G.Colorable (2 ^ j) := by
  rw [wordsCover_iff_bit_coloring]
  constructor
  · rintro ⟨C⟩
    simpa using C.colorable
  · intro h
    exact ⟨h.toColoring (by simp)⟩

end Feit.ConductorWidth.Graph

