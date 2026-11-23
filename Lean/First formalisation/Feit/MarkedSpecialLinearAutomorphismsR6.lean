import Feit.MarkedLinearCoefficientAutomorphismsR6
import Feit.MarkedLinearGraphAutomorphismR6
import Feit.MarkedLinearRadicalNormalizerR6
import Feit.LinearCoefficientAutomorphismsR3

/-! Literal determinant-one restrictions of the marked coefficient and
corrected graph automorphisms, with their actual GL inclusion squares. -/

noncomputable section
namespace Feit.MarkedSpecialLinearAutomorphismsR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearRadicalNormalizerR6 MatrixGraphFrobeniusR3

variable (K : Type*) [Field K] (l v : ℕ)

theorem toGL_coefficients (τ : K ≃+* K) (g : Matrix.SpecialLinearGroup (Index l v) K) :
    Matrix.SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear τ g) =
      coefficients τ (Matrix.SpecialLinearGroup.toGL g) := Units.ext rfl

def graphValue (g : Matrix.SpecialLinearGroup (Index l v) K) : Matrix.SpecialLinearGroup (Index l v) K :=
  ⟨(MarkedLinearGraphAutomorphismR6.graph K l v (Matrix.SpecialLinearGroup.toGL g)).val,
    (MarkedLinearGraphAutomorphismR6.determinant_one_iff K l v _).mpr g.property⟩

theorem toGL_graphValue (g : Matrix.SpecialLinearGroup (Index l v) K) :
    Matrix.SpecialLinearGroup.toGL (graphValue K l v g) =
      MarkedLinearGraphAutomorphismR6.graph K l v (Matrix.SpecialLinearGroup.toGL g) := Units.ext rfl

def graph : MulAut (Matrix.SpecialLinearGroup (Index l v) K) where
  toFun := graphValue K l v
  invFun := graphValue K l v
  left_inv g := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_graphValue, toGL_graphValue]
    exact MarkedLinearGraphAutomorphismR6.graph_involutive K l v _
  right_inv g := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_graphValue, toGL_graphValue]
    exact MarkedLinearGraphAutomorphismR6.graph_involutive K l v _
  map_mul' g h := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_graphValue, map_mul, map_mul, map_mul, toGL_graphValue, toGL_graphValue]

theorem toGL_graph (g : Matrix.SpecialLinearGroup (Index l v) K) :
    Matrix.SpecialLinearGroup.toGL (graph K l v g) =
      MarkedLinearGraphAutomorphismR6.graph K l v (Matrix.SpecialLinearGroup.toGL g) :=
  toGL_graphValue K l v g

theorem coefficients_parabolic_iff (τ : K ≃+* K) (g : Matrix.SpecialLinearGroup (Index l v) K) :
    LinearCoefficientAutomorphismsR3.specialLinear τ g ∈ specialParabolic K l v ↔
      g ∈ specialParabolic K l v := by
  change Matrix.SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear τ g) ∈
    parabolic K l v ↔ Matrix.SpecialLinearGroup.toGL g ∈ parabolic K l v
  rw [toGL_coefficients, MarkedLinearCoefficientAutomorphismsR6.parabolic_mem_iff]

theorem coefficients_levi_iff (τ : K ≃+* K) (g : Matrix.SpecialLinearGroup (Index l v) K) :
    LinearCoefficientAutomorphismsR3.specialLinear τ g ∈ specialLevi K l v ↔ g ∈ specialLevi K l v := by
  change Matrix.SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear τ g) ∈
    levi K l v ↔ Matrix.SpecialLinearGroup.toGL g ∈ levi K l v
  rw [toGL_coefficients, MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff]

theorem coefficients_radical_iff (τ : K ≃+* K) (g : Matrix.SpecialLinearGroup (Index l v) K) :
    LinearCoefficientAutomorphismsR3.specialLinear τ g ∈ specialRadical K l v ↔
      g ∈ specialRadical K l v := by
  change Matrix.SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear τ g) ∈
    MarkedLinearParabolicProjectionR6.unipotentRadical K l v ↔
      Matrix.SpecialLinearGroup.toGL g ∈ MarkedLinearParabolicProjectionR6.unipotentRadical K l v
  rw [toGL_coefficients, MarkedLinearCoefficientAutomorphismsR6.radical_mem_iff]

theorem graph_parabolic_iff (g : Matrix.SpecialLinearGroup (Index l v) K) :
    graph K l v g ∈ specialParabolic K l v ↔ g ∈ specialParabolic K l v := by
  change Matrix.SpecialLinearGroup.toGL (graph K l v g) ∈ parabolic K l v ↔
    Matrix.SpecialLinearGroup.toGL g ∈ parabolic K l v
  rw [toGL_graph, MarkedLinearGraphAutomorphismR6.parabolic_mem_iff]

theorem graph_levi_iff (g : Matrix.SpecialLinearGroup (Index l v) K) :
    graph K l v g ∈ specialLevi K l v ↔ g ∈ specialLevi K l v := by
  change Matrix.SpecialLinearGroup.toGL (graph K l v g) ∈ levi K l v ↔
    Matrix.SpecialLinearGroup.toGL g ∈ levi K l v
  rw [toGL_graph, MarkedLinearGraphAutomorphismR6.levi_mem_iff]

theorem graph_radical_iff (g : Matrix.SpecialLinearGroup (Index l v) K) :
    graph K l v g ∈ specialRadical K l v ↔ g ∈ specialRadical K l v := by
  change Matrix.SpecialLinearGroup.toGL (graph K l v g) ∈
    MarkedLinearParabolicProjectionR6.unipotentRadical K l v ↔
      Matrix.SpecialLinearGroup.toGL g ∈ MarkedLinearParabolicProjectionR6.unipotentRadical K l v
  rw [toGL_graph, MarkedLinearGraphAutomorphismR6.radical_mem_iff]

end Feit.MarkedSpecialLinearAutomorphismsR6
