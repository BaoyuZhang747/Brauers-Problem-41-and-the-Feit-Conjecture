import Feit.ConductorWidthGraphCut
import Feit.ConductorWidthGConn
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! For a connected graph, the actual vertex-to-edge difference map
has precisely the constant labelings as its kernel. Rank-nullity yields
the manuscript's dimension |vertices|-1. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Graph
open Code

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
local instance graphDimensionEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

theorem difference_constant (a : F₂) : difference G (fun _ => a) = 0 := by
  funext e
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro u v huv
  exact CharTwo.add_self_eq_zero a

theorem kernel_constant (hc : G.Connected) {f : V → F₂}
    (hf : f ∈ (difference G).ker) (u v : V) : f u = f v := by
  have hstep {a b : V} (hab : G.Adj a b) : f a = f b := by
    have he := congrFun (LinearMap.mem_ker.mp hf) ⟨s(a, b), hab⟩
    exact CharTwo.add_eq_zero.mp he
  obtain ⟨p⟩ := hc u v
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (hstep hab).trans ih

def constantKernelEquiv (hc : G.Connected) (v₀ : V) :
    F₂ ≃ₗ[F₂] (difference G).ker where
  toFun a := ⟨fun _ => a, LinearMap.mem_ker.mpr (difference_constant G a)⟩
  invFun f := f.val v₀
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext v
    exact kernel_constant G hc f.property v₀ v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cutCode_finrank (hc : G.Connected) :
    Module.finrank F₂ (cutCode G) = Fintype.card V - 1 := by
  letI : Nonempty V := hc.nonempty
  let v₀ : V := Classical.choice inferInstance
  have hk : Module.finrank F₂ (difference G).ker = 1 := by
    rw [← (constantKernelEquiv G hc v₀).finrank_eq]
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (difference G)
  rw [hk, Module.finrank_pi] at h
  change Module.finrank F₂ (cutCode G) + 1 = Fintype.card V at h
  omega

end Feit.ConductorWidth.Graph
