import Feit.MarkedSpecialLinearAutomorphismsR6
import Feit.StandardLinearAutomorphismsR3

/-! The explicitly corrected marked graph is in the existing generated
matrix-automorphism group. No generation of the full automorphism group
or arbitrary lift is assumed here. -/

noncomputable section
namespace Feit.MarkedLinearGeneratedAutomorphismsR6
open MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6

variable (K : Type) [Field K] (l v : ℕ)

theorem graph_eq_conjugated_standard : MarkedSpecialLinearAutomorphismsR6.graph K l v =
    (StandardLinearAutomorphismsR3.graph K (Index l v)).trans
      (LinearMatrixConjugationR3.specialLinear (formUnit K l v)) := by
  apply MulEquiv.ext
  intro g
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [MarkedSpecialLinearAutomorphismsR6.toGL_graph]
  change _ = Matrix.SpecialLinearGroup.toGL
    (LinearMatrixConjugationR3.specialLinear (formUnit K l v)
      (StandardLinearAutomorphismsR3.graph K (Index l v) g))
  rw [LinearMatrixConjugationR3.toGL_specialLinear, StandardLinearAutomorphismsR3.toGL_graph,
    MarkedLinearGraphAutomorphismR6.graph_conjugation]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem graph_mem_generated : MarkedSpecialLinearAutomorphismsR6.graph K l v ∈
    StandardLinearAutomorphismsR3.generated K (Index l v) p := by
  rw [graph_eq_conjugated_standard]
  exact (StandardLinearAutomorphismsR3.generated K (Index l v) p).mul_mem
    (StandardLinearAutomorphismsR3.conjugation_mem K (Index l v) p (formUnit K l v))
    (StandardLinearAutomorphismsR3.graph_mem K (Index l v) p)

end Feit.MarkedLinearGeneratedAutomorphismsR6
