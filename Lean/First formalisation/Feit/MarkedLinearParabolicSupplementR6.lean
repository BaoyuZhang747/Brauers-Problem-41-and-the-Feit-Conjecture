import Feit.MarkedLinearGeneratedAutomorphismsR6
import Feit.ParabolicAutomorphismSupplementR6
import Feit.OrdinaryKernelSelectedPairInertiaR6
import Feit.StandardLinearGenerationR3

/-! Construct the subgroup supplement for the actual marked SL parabolic.
Literal generator lifts and GL=SL*P discharge the generic factorization;
the full automorphism endpoint retains the existing precise KL input. -/

noncomputable section
namespace Feit.MarkedLinearParabolicSupplementR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedUnitaryHyperbolicFormR6

variable (K : Type) [Field K] [Finite K] (l v : ℕ)

def conjugation : ambient K l v →* MulAut (Matrix.SpecialLinearGroup (Index l v) K) :=
  OrdinaryKernelSelectedPairInertiaR6.conjugationHom Matrix.GeneralLinearGroup.det
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v))

theorem conjugation_square (g : ambient K l v) (x : Matrix.SpecialLinearGroup (Index l v) K) :
    Matrix.SpecialLinearGroup.toGL (conjugation K l v g x) =
      g * Matrix.SpecialLinearGroup.toGL x * g⁻¹ :=
  OrdinaryKernelSelectedPairInertiaR6.conjugation_original _ _ _ _ g x

theorem conjugation_eq (g : ambient K l v) :
    conjugation K l v g = LinearMatrixConjugationR3.specialLinear g := by
  apply MulEquiv.ext
  intro x
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [conjugation_square, LinearMatrixConjugationR3.toGL_specialLinear]

theorem parabolic_conjugation (g : parabolic K l v) :
    conjugation K l v g.val ∈ BKNT.subgroupAutomorphisms (specialParabolic K l v) := by
  intro x
  change Matrix.SpecialLinearGroup.toGL (conjugation K l v g.val x) ∈ parabolic K l v ↔
    Matrix.SpecialLinearGroup.toGL x ∈ parabolic K l v
  rw [conjugation_square]
  constructor
  · intro hx
    have h := (parabolic K l v).mul_mem
      ((parabolic K l v).mul_mem ((parabolic K l v).inv_mem g.property) hx) g.property
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
  · intro hx
    exact (parabolic K l v).mul_mem ((parabolic K l v).mul_mem g.property hx)
      ((parabolic K l v).inv_mem g.property)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem generators_lift_factor (α : MulAut (Matrix.SpecialLinearGroup (Index l v) K))
    (hα : α ∈ StandardLinearAutomorphismsR3.generators K (Index l v) p) :
    LiftedPairFactorizationR6.HasLiftPairFactor Matrix.SpecialLinearGroup.toGL
      (conjugation K l v) (BKNT.subgroupAutomorphisms (specialParabolic K l v)) α := by
  rcases hα with ⟨g,rfl⟩ | ⟨τ,rfl⟩ | rfl
  · refine ⟨MulAut.conj g, ?_, g, 1, ?_⟩
    · intro x
      exact (LinearMatrixConjugationR3.toGL_specialLinear g x).symm
    · simp only [Subgroup.coe_one, mul_one, conjugation_eq]
  · refine ⟨MatrixGraphFrobeniusR3.coefficients τ.toRingEquiv, ?_, 1,
      ⟨LinearCoefficientAutomorphismsR3.specialLinear τ.toRingEquiv, ?_⟩, ?_⟩
    · intro x
      exact (MarkedSpecialLinearAutomorphismsR6.toGL_coefficients K l v τ.toRingEquiv x).symm
    · exact MarkedSpecialLinearAutomorphismsR6.coefficients_parabolic_iff K l v τ.toRingEquiv
    · simp only [map_one, one_mul]
  · refine ⟨MatrixGraphFrobeniusR3.inverseTranspose, ?_, (formUnit K l v)⁻¹,
      ⟨MarkedSpecialLinearAutomorphismsR6.graph K l v, ?_⟩, ?_⟩
    · intro x
      exact (StandardLinearAutomorphismsR3.toGL_graph K (Index l v) x).symm
    · exact MarkedSpecialLinearAutomorphismsR6.graph_parabolic_iff K l v
    · change StandardLinearAutomorphismsR3.graph K (Index l v) =
        conjugation K l v ((formUnit K l v)⁻¹) * MarkedSpecialLinearAutomorphismsR6.graph K l v
      rw [map_inv, conjugation_eq, MarkedLinearGeneratedAutomorphismsR6.graph_eq_conjugated_standard]
      exact (inv_mul_cancel_left _ _).symm

theorem generated_subgroup_factor (hl : 0 < l)
    (α : MulAut (Matrix.SpecialLinearGroup (Index l v) K))
    (hα : α ∈ StandardLinearAutomorphismsR3.generated K (Index l v) p) :
    ∃ n : Matrix.SpecialLinearGroup (Index l v) K,
      ∃ b : BKNT.subgroupAutomorphisms (specialParabolic K l v), α = MulAut.conj n * b.val :=
  ParabolicAutomorphismSupplementR6.generated_inner_subgroup_factor
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (conjugation K l v) (conjugation_square K l v) (specialParabolic K l v) (parabolic K l v)
    (exists_specialLinear_parabolic_factor K l v hl) (parabolic_conjugation K l v)
    (StandardLinearAutomorphismsR3.generators K (Index l v) p)
    (generators_lift_factor K l v p) α hα

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) K)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient K (Index l v))]

include p hKL in
theorem full_subgroup_factor (hl : 0 < l) (hn : 3 ≤ Fintype.card (Index l v))
    (α : MulAut (Matrix.SpecialLinearGroup (Index l v) K)) :
    ∃ n : Matrix.SpecialLinearGroup (Index l v) K,
      ∃ b : BKNT.subgroupAutomorphisms (specialParabolic K l v), α = MulAut.conj n * b.val := by
  apply generated_subgroup_factor K l v p hl α
  rw [StandardLinearGenerationR3.generated_eq_top hKL p K (Index l v) hn]
  trivial

end Feit.MarkedLinearParabolicSupplementR6
