import Feit.LinearCoefficientAutomorphismsR3
import Feit.LinearMatrixConjugationR3

/-! Concrete standard automorphisms of the actual special linear group:
GL conjugations, coefficient automorphisms over the prime field, and
inverse transpose. The generated subgroup is defined, with no assertion
that it is the entire automorphism group. -/

noncomputable section
namespace Feit.StandardLinearAutomorphismsR3

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

def graphValue (u : Matrix.SpecialLinearGroup n K) : Matrix.SpecialLinearGroup n K :=
  (u⁻¹).transpose

theorem toGL_graphValue (u : Matrix.SpecialLinearGroup n K) :
    Matrix.SpecialLinearGroup.toGL (graphValue K n u) =
      MatrixGraphFrobeniusR3.inverseTranspose (Matrix.SpecialLinearGroup.toGL u) := by
  apply Units.ext
  rfl

def graph : MulAut (Matrix.SpecialLinearGroup n K) where
  toFun := graphValue K n
  invFun := graphValue K n
  left_inv u := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_graphValue, toGL_graphValue]
    exact MatrixGraphFrobeniusR3.inverseTranspose.left_inv _
  right_inv u := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_graphValue, toGL_graphValue]
    exact MatrixGraphFrobeniusR3.inverseTranspose.right_inv _
  map_mul' u v := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_graphValue, map_mul, map_mul, map_mul, toGL_graphValue, toGL_graphValue]

theorem toGL_graph (u : Matrix.SpecialLinearGroup n K) :
    Matrix.SpecialLinearGroup.toGL (graph K n u) =
      MatrixGraphFrobeniusR3.inverseTranspose (Matrix.SpecialLinearGroup.toGL u) :=
  toGL_graphValue K n u

@[simp] theorem graph_matrix (u : Matrix.SpecialLinearGroup n K) :
    (graph K n u : Matrix n n K) = ((u⁻¹ : Matrix.SpecialLinearGroup n K) : Matrix n n K).transpose := rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

/-- This is an explicit set of actual matrix automorphisms, not a free
predicate of generators. -/
def generators : Set (MulAut (Matrix.SpecialLinearGroup n K)) :=
  {α | (∃ g : (Matrix n n K)ˣ, α = LinearMatrixConjugationR3.specialLinear g) ∨
    (∃ σ : K ≃ₐ[ZMod p] K, α = LinearCoefficientAutomorphismsR3.specialLinear σ.toRingEquiv) ∨
    α = graph K n}

def generated : Subgroup (MulAut (Matrix.SpecialLinearGroup n K)) :=
  Subgroup.closure (generators K n p)

theorem conjugation_mem (g : (Matrix n n K)ˣ) :
    LinearMatrixConjugationR3.specialLinear g ∈ generated K n p :=
  Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)

theorem coefficients_mem (σ : K ≃ₐ[ZMod p] K) :
    LinearCoefficientAutomorphismsR3.specialLinear σ.toRingEquiv ∈ generated K n p :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨σ, rfl⟩))

theorem graph_mem : graph K n ∈ generated K n p :=
  Subgroup.subset_closure (Or.inr (Or.inr rfl))

theorem inner_le_generated : (MulAut.conj : Matrix.SpecialLinearGroup n K →*
    MulAut (Matrix.SpecialLinearGroup n K)).range ≤ generated K n p := by
  rintro _ ⟨g, rfl⟩
  have he : MulAut.conj g = LinearMatrixConjugationR3.specialLinear (Matrix.SpecialLinearGroup.toGL g) := by
    apply MulEquiv.ext
    intro u
    exact (LinearMatrixConjugationR3.specialLinear_inner g u).symm
  rw [he]
  exact conjugation_mem K n p _

end Feit.StandardLinearAutomorphismsR3
