import Feit.ConductorWidthCode
import Feit.ConductorWidthGBase
import Mathlib.Algebra.CharP.Two

/-! The literal binary cut code on the unordered edges of a finite simple
graph. The actual vertex-to-edge difference map is linear, and its image
has full support because the graph has no loops. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Graph
open Code

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

local instance : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

def difference : (V → F₂) →ₗ[F₂] (G.edgeSet → F₂) where
  toFun f e := Sym2.lift ⟨fun u v => f u + f v, fun u v => add_comm _ _⟩ e.val
  map_add' f g := by
    funext e
    rcases e with ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e ?_
    intro u v huv
    change (f u + g u) + (f v + g v) = (f u + f v) + (g u + g v)
    ring
  map_smul' a f := by
    funext e
    rcases e with ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e ?_
    intro u v huv
    change a * f u + a * f v = a * (f u + f v)
    ring

@[simp] theorem difference_edge (f : V → F₂) {u v : V} (huv : G.Adj u v) :
    difference G f ⟨s(u, v), huv⟩ = f u + f v := rfl

def cutCode : Submodule F₂ (G.edgeSet → F₂) := (difference G).range

theorem cutCode_fullSupport : FullSupport (cutCode G) := by
  classical
  rintro ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro u v huv
  let f : V → F₂ := fun w => if w = u then 1 else 0
  refine ⟨⟨difference G f, ⟨f, rfl⟩⟩, ?_⟩
  change f u + f v ≠ 0
  simp [f, G.ne_of_adj huv, (G.ne_of_adj huv).symm]


end Feit.ConductorWidth.Graph

